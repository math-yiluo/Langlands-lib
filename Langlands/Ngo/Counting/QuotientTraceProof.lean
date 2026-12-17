import Langlands.Ngo.Counting.QuotientTrace
import Langlands.Ngo.Counting.QuotientTwistsProof
import Langlands.Ngo.Counting.PointCharacterProof
import Langlands.Ngo.Counting.SchemeTraceProof
import Langlands.CategoryTheory.GroupoidCardinality.Basic
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof

/-! # Transport of the weighted trace formula to rational quotient objects -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint PresheafTorsor ActionStabilizer
open Langlands.GroupoidCardinality Langlands.ProfiniteCohomology

universe u

/-- Pulling the diagonal back along the action graph cuts out the stabilizer
inside the product of the group and the action space. -/
private theorem compactStabilizers (k : Type u) [Field k]
    (G : CommGroupScheme (Spec (.of k))) [QuasiCompact G.X.hom]
    {X : Over (Spec (.of k))} [IsSeparated X.hom] (a : SchemeAction G.toGrp X) :
    HasQuasiCompactGeometricStabilizers k G a := by
  have hd : (lift (𝟙 X) (𝟙 X)).left = pullback.diagonal X.hom := by
    apply pullback.hom_ext
    · rw [diag_left_fst, pullback.diagonal_fst]
    · rw [diag_left_snd, pullback.diagonal_snd]
  have hi : IsClosedImmersion (pullback.fst (graph a) (lift (𝟙 X) (𝟙 X))).left := by
    apply MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_stab_left a).flip
    rw [hd]
    exact IsSeparated.isClosedImmersion_diagonal
  have hp : QuasiCompact (stabProj a).left := by
    rw [← stab_fst_left_snd]
    infer_instance
  intro x
  infer_instance

private theorem weight_eq {C : Type*} [Category* C] {K : Type*} {w v : Weight C K}
    (h : ∀ x, w.val x = v.val x) : w = v := by
  cases w
  cases v
  congr
  exact funext h

/-- Transfer the geometric trace formula through the equivalence of groupoids,
using the continuous cocycle of the chosen section to compare weights. -/
theorem quotientTrace : QuotientTraceStatement.{u} := by
  intro ℓ _ k _ _ _ _ _ _ G _ _ X _ _ _ a c H
  let := geometricAction k G a
  obtain ⟨hs, s, e, cl, he, _, hcl⟩ := quotientTwists k G X (compactStabilizers k G a)
  obtain ⟨h, htrace⟩ := schemeTrace ℓ k G X a
  refine ⟨h.of_equivalence e, hs, cl, fun A => ⟨⟨s A⟩, hcl A⟩, ?_⟩
  intro κ
  have : Finite (componentGroup k G) := (pointComponents k G).2.1 inferInstance
  obtain ⟨_, _, hchar⟩ := pointCharacter.{u, 0} k G
  obtain ⟨χ, hχ, _⟩ := ((hchar (PadicAlgCl ℓ)ˣ).1 κ).1
  obtain ⟨F, hF, hmass⟩ := htrace χ hχ.1
  refine ⟨χ, hχ, F, hF, ?_⟩
  let w := twistWeight (geometricFrobeniusOnPoints k G.toGrp) (pointFrobenius k X)
    (geometricAction_frobenius k G a) (χ.comp c) hχ.1
  have hw : torsorWeight k G cl κ = w.pullback e.functor := by
    apply weight_eq
    intro A
    obtain ⟨z, hz, hc⟩ := hcl A (s A)
    change (κ (cl.val A) : PadicAlgCl ℓ) = (χ (c (e.functor.obj A).back.twist) : PadicAlgCl ℓ)
    rw [hc, (he A).2, ← hz, hχ.2 z]
  rw [hw, weightedCard_pullback]
  exact hmass

end Langlands.Ngo.Counting
