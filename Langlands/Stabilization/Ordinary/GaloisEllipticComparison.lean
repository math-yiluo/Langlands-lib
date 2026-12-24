import Langlands.Stabilization.Ordinary.EllipticComparison
import Langlands.Stabilization.Elliptic.GaloisTriple
import Langlands.Stabilization.Ordinary.GaloisForm

/-! # From Kottwitz's elliptic data to the global endoscopic setting -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme Langlands.Galois
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Geometric Langlands.Stabilization.Elliptic

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Elliptic

variable {F : Type} [Field F] [NumberField F]
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)} (A : GaloisEllipticDatum F L)

/-- Local triviality at the standard embedding gives local triviality for
any geometric closure map at the same place. -/
theorem GaloisEllipticDatum.atClosureMap {K : Type} [Field K] [Algebra F K]
    (b : ClosureMap F K) (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure K)
    (h : IsLocallyTrivialAt L A.D.cocycle (decompositionMonoidHom K ι)) :
    IsLocallyTrivialAt L A.D.cocycle b.res.toMonoidHom := by
  obtain ⟨g, hg⟩ := b.res_conjugate ι
  obtain ⟨s, hs⟩ := A.D.onto g
  have hu : (s, g) ∈ L.group := A.D.le hs
  exact h.conjugate A.D.isCocycle hu hg

/-- The local Galois group at a complex place is trivial. -/
theorem GaloisEllipticDatum.atComplex (w : NumberField.InfinitePlace F) (hw : ¬w.IsReal)
    (b : ClosureMap F w.Completion) :
    IsLocallyTrivialAt L A.D.cocycle b.res.toMonoidHom := by
  let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
    (NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw)
  let : IsAlgClosed w.Completion := ⟨fun f => Polynomial.Splits.of_splits_map
    e.toRingHom (IsAlgClosed.splits _) (fun x _ => e.surjective x)⟩
  refine ⟨1, Subgroup.one_mem _, fun σ x _ => ?_⟩
  have hσ : σ = 1 := by
    apply AlgEquiv.ext
    intro y
    obtain ⟨a, rfl⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := w.Completion) (K := AlgebraicClosure w.Completion)).2 y
    exact σ.commutes a
  have h1 : A.D.cocycle 1 = 1 := by
    have h := A.D.isCocycle.2.2 1 L.group.one_mem 1
    simpa using (mul_left_cancel (show A.D.cocycle 1 * A.D.cocycle 1 = A.D.cocycle 1 * 1
      from by simpa using h.symm))
  simp [hσ, h1]

end Langlands.Stabilization.Elliptic

namespace Langlands.Endoscopy.Global.Setting

variable {F : Type} [Field F] [NumberField F] (S : Setting F)

theorem fromGaloisElliptic_local (A : GaloisEllipticDatum F S.galoisL) (v : Place F) :
    IsLocallyTrivialAt S.galoisL A.D.cocycle (S.G.localization v).closure.res.toMonoidHom := by
  cases v with
  | inr v =>
    exact A.atClosureMap _ _ (A.finite_lift v)
  | inl w =>
    by_cases hw : w.IsReal
    · exact A.atClosureMap _ _ (A.real_lift ⟨w, hw⟩)
    · exact A.atComplex w hw _

end Langlands.Endoscopy.Global.Setting
