import Langlands.GroupScheme.Loop.SmoothAffineLinearImmersion
import Langlands.GroupScheme.Loop.IntegralLine
import Langlands.GroupScheme.Loop.LineCharacter
import Langlands.GroupScheme.Loop.CharacterOrbit
import Langlands.GroupScheme.Loop.BlockImmersion
import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersionComp
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Linear immersion of the affine Grassmannian of a smooth affine group -/

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme.HomogeneousQuotientFromEmbedding

namespace Langlands.GroupScheme.Loop

private theorem linearImmersionOfQuotient (K : Type u) [Field K]
    (J : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [Smooth J.X.hom] [IsAffineHom J.X.hom] (n : ℕ)
    (f : J ⟶ GeneralLinear.groupScheme (Fin n) (CommRingCat.of (PowerSeries K)) ⊗
      (Gm (Spec (CommRingCat.of (PowerSeries K)))).toGrp)
    (hf : IsClosedSubgroup f) (Q : HomogeneousQuotient f) [Q.scheme.left.IsQuasiAffine] :
    ∃ (r : ℕ) (α : grassmannian (k := CommRingCat.of K) J ⟶
        grassmannian (k := CommRingCat.of K)
          (GeneralLinear.groupScheme (Fin r) (CommRingCat.of (PowerSeries K)))),
      IsImmersionOnAffines α := by
  let hG := blockReductive (CommRingCat.of (PowerSeries K)) n
  let := hG.isAffineHom
  let := hG.smooth
  let := hf.mono_overHom
  have hα := mapGroupOfTwists_isImmersionOnAffines_of_quasiAffine
    (k := CommRingCat.of K) FppfTorsor.twistedTorsorStatement Q
  obtain ⟨r, β, hβ⟩ := blockImmersion K n
  exact ⟨r, _, (@affineImmersionComp _ _ _ _).2.2 _ β hα hβ⟩

/-- The affine Grassmannian of a smooth affine group over a formal disc admits an
immersion on affine tests into a general linear affine Grassmannian. -/
theorem smoothAffineLinearImmersion : SmoothAffineLinearImmersionStatement.{u} := by
  intro K _ J hJ hA
  let R := CommRingCat.of (PowerSeries K)
  obtain ⟨D⟩ := IntegralLinearEmbedding.exists_closedEmbedding J
  let G := GeneralLinear.groupScheme (Fin D.rank) R
  let : IsAffineHom G.X.hom := GeneralLinear.isAffineHom_groupScheme (Fin D.rank) R
  let : Smooth G.X.hom := GeneralLinear.smoothStatement (Fin D.rank) R
  obtain ⟨n, j, ρ, hρ⟩ :=
    IntegralLinearEmbedding.exists_line_of_pid G J D.representation D.closed
  obtain ⟨χ, hχ⟩ := exists_lineCharacter R G J D.representation n j ρ (fun T x => (hρ T x).mp)
  let hP := blockReductive R D.rank
  let := hP.isAffineHom
  let := hP.smooth
  obtain ⟨Q, hQ⟩ := CharacterOrbit.exists_quotient D.representation χ j ρ hρ hχ D.closed hJ
  exact linearImmersionOfQuotient K J D.rank (lift D.representation χ)
    (CharacterOrbit.graph_closed D.representation χ D.closed) Q

end Langlands.GroupScheme.Loop
