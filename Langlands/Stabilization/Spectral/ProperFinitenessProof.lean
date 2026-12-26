import Langlands.Stabilization.Spectral.ProperFiniteness
import Langlands.GroupScheme.Rational.SemistandardSpectralFinitenessProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.StandardLeviNormalizerQuotientProof
import Langlands.GroupScheme.GaloisPointRational

/-! # Finiteness by cocharacter transport and the twisted normalizer torsor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete GaloisPointComparison LeviWeyl

universe u w

namespace ProperFamily

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {D : InductionData F G} {B : Datum D.hG A} {κ : Type w} (R : ProperFamily D B κ)

local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "base" => Over.mk (𝟙 (Spec (CommRingCat.of F)))

private def principal : rationalPoints G →* AdelicGroupPoints F G :=
  (AdelicGroupPoints.rational F G).comp (rationalCoeffEquiv F G).toMonoidHom

private theorem diagonal_levi (l : κ) :
    ((SubgroupFunctor.range ((R.P l).l ≫ (R.P l).p)).carrier base).map principal =
      (R.levi l).MF := by
  let j := (R.P l).l ≫ (R.P l).p
  have h (x : rationalPoints (R.M l)) :
      principal (rationalPoints.map j x) =
        map F (R.M l) G j (AdelicGroupPoints.rational F (R.M l) (rationalCoeffEquiv F (R.M l) x)) := by
    change AdelicGroupPoints.rational F G (rationalCoeffEquiv F G (rationalPoints.map j x)) = _
    rw [rationalCoeffEquiv_map]
    exact DFunLike.congr_fun (rational_naturality F (R.M l) j) _
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨rationalCoeffEquiv F (R.M l) x, (h x).symm⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (rationalCoeffEquiv F (R.M l)).surjective y
    exact ⟨_, ⟨x, rfl⟩, h x⟩

private theorem transported_index {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} (hi : IsMaximalSplitTorus i) (l : κ) :
    ∃ q : SemistandardSpectralIndex i, ∃ g ∈ Γ,
      ((q.levi.carrier base).map principal).map (MulAut.conj g).toMonoidHom = (R.levi l).MF := by
  let X := R.P l
  obtain ⟨g, e, he⟩ := (maximalSplitTorusConjugacy F G D.hG).1
    _ T X.r.data.i i X.r.isCompatible.maximalSplit hi
  obtain ⟨ζ, _, _, hz⟩ := X.r.isCompatible.realization
  let q := SemistandardSpectralIndex.ofCocharacter (i := i) D.hG (ζ ≫ Additive.ofMul e.hom)
  have eq : SubgroupFunctor.range (X.l ≫ X.p) = q.levi.comap (G.innerIso g).hom := by
    rw [hz, Dynamic.centralizer_eq_comap_of_iso _ (G.innerIso g), Category.assoc, he]
    rfl
  have hiff (x : rationalPoints G) :
      x ∈ (SubgroupFunctor.range (X.l ≫ X.p)).carrier base ↔ g * x * g⁻¹ ∈ q.levi.carrier base := by
    rw [eq, ← StandardLeviNormalizerQuotient.comp_innerIso_hom_base]
    rfl
  refine ⟨q, (principal g)⁻¹, (Γ).inv_mem ⟨rationalCoeffEquiv F G g, rfl⟩, ?_⟩
  rw [← R.diagonal_levi l]
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨g⁻¹ * x * g, (hiff _).mpr ?_, ?_⟩
    · rwa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group]
    · simp [map_mul, map_inv]
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, ⟨_, (hiff x).mp hx, rfl⟩, ?_⟩
    simp [map_mul, map_inv]
    group

private theorem same_class {l l' : κ} {H : Subgroup (AdelicGroupPoints F G)}
    {g g' : AdelicGroupPoints F G} (hg : g ∈ Γ) (hg' : g' ∈ Γ)
    (he : H.map (MulAut.conj g).toMonoidHom = (R.levi l).MF)
    (he' : H.map (MulAut.conj g').toMonoidHom = (R.levi l').MF) : l = l' := by
  have h := R.covers (R.P l).p (R.P l).l (R.P l).r.isCompatible.parabolic
    (R.P l).r.isCompatible.levi (R.proper l)
  apply h.unique
  · refine ⟨1, (Γ).one_mem, ?_⟩
    have h₁ : (MulAut.conj (1 : AdelicGroupPoints F G)).toMonoidHom = MonoidHom.id _ := by
      ext
      simp
    rw [h₁, Subgroup.map_id]
    rfl
  · refine ⟨g' * g⁻¹, (Γ).mul_mem hg' ((Γ).inv_mem hg), ?_⟩
    change (R.levi l).MF.map _ = _
    have eq : (MulAut.conj (g' * g⁻¹)).toMonoidHom.comp (MulAut.conj g).toMonoidHom =
        (MulAut.conj g').toMonoidHom := by
      ext x
      simp
      group
    rw [← he, Subgroup.map_map, eq, he']

include R in
private theorem finite_indices : Finite κ := by
  classical
  cases isEmpty_or_nonempty κ with
  | inl h => exact inferInstance
  | inr h =>
    let l₀ := Classical.choice h
    have hi := (R.P l₀).r.isCompatible.maximalSplit
    let := semistandardSpectralFiniteness F G D.hG _ _ hi
    choose q g hg he using R.transported_index hi
    apply Finite.of_injective q
    intro l l' e
    apply R.same_class (hg l) (hg l') (he l)
    rw [e]
    exact he l'

private theorem finite_regular (hc : LeviWeylCountStatement) (l : κ) :
    Finite (RegularClass (R.levi l)) := by
  have hn : normalizerOrder (R.P l) ≠ 0 := by
    intro h
    have hh := (hc (R.P l)).2
    rw [h, mul_zero] at hh
    exact (Nat.ne_of_gt (show 0 < ambientOrder (R.P l) from Nat.card_pos)) hh
  let : Finite (WeylGroup Γ (R.levi l).MF) := Nat.finite_of_card_ne_zero hn
  have : Finite (TwistedClass Γ (R.levi l).MF B.θ) := by
    cases isEmpty_or_nonempty (TwistedClass Γ (R.levi l).MF B.θ) with
    | inl h => exact inferInstance
    | inr h => exact Finite.of_equiv _ (torsorEquiv (Classical.choice h))
  unfold RegularClass
  infer_instance

end ProperFamily

/-- A proper family has finitely many indices, and under the rational Weyl count each of
its sets of regular twisted classes is finite. -/
theorem properFiniteness : ProperFinitenessStatement.{u,w} := by
  intro F _ _ G _ _ _ A _ _ _ D B κ R
  exact ⟨R.finite_indices, R.finite_regular⟩

end Langlands.Stabilization.Spectral
