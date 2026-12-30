import Langlands.Endoscopy.Global.InducedTorusProductUnramified
import Langlands.Stabilization.TwistedElliptic.RegularPrenormQuasiSplit
import Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # Splitting over the inertia fixed field for products of tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel

namespace Langlands

open GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable

universe u

/-- A torus has a split maximal torus exactly when it splits. -/
theorem GroupScheme.IsTorus.hasSplitMaximalTorus_iff {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} (h : IsTorus G) :
    HasSplitMaximalTorus G ↔ IsSplitTorus G := by
  constructor
  · rintro ⟨T, i, hs, hi⟩
    have : IsIso i := hi.isIso_of_torus h
    exact IsSplitTorus.of_iso (asIso i).symm hs
  · intro hs
    have : Smooth G.X.hom := h.smooth
    have : IsAffineHom G.X.hom := h.isConnectedReductive_of_fieldSplitting.isAffineHom
    obtain ⟨T, i, hi⟩ := maximalTorusExistence k G
    have : IsIso i := hi.isIso_of_torus h
    exact ⟨T, i, IsSplitTorus.of_iso (asIso i) hs, hi⟩

namespace Stabilization.Conventions

/-- For a torus over a local field the unramified condition reduces to splitting
over the inertia fixed field. -/
theorem groupUnramified_iff_of_isTorus {K : Type u} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (h : IsTorus G) :
    groupUnramified G ↔ IsSplitTorus (baseChanged K (inertiaFixedField K) G) := by
  have hqs := TwistedElliptic.RegularPrenormQuasiSplit.isQuasiSplit_of_isTorus h
  change IsQuasiSplit G ∧ HasSplitMaximalTorus (baseChanged K (inertiaFixedField K) G) ↔ _
  exact (and_iff_right hqs).trans (h.baseChange (K := inertiaFixedField K)).hasSplitMaximalTorus_iff

/-- For tori over any subfield of a nonarchimedean local field, unramifiedness
after extending scalars to the local field is preserved by products. -/
theorem groupUnramified_baseChanged_prod_of_isTorus
    {F K : Type u} [Field F] [Field K] [Algebra F K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (h₁ : groupUnramified (baseChanged F K T.toGrp))
    (h₂ : groupUnramified (baseChanged F K U.toGrp)) :
    groupUnramified (baseChanged F K (CommGroupScheme.prod T U).toGrp) := by
  let b := baseMap F K
  let c := baseMap K (inertiaFixedField K)
  let B := GroupScheme.baseChange b
  let C := GroupScheme.baseChange c
  have hsT := (groupUnramified_iff_of_isTorus (hT.baseChange (K := K))).mp h₁
  have hsU := (groupUnramified_iff_of_isTorus (hU.baseChange (K := K))).mp h₂
  have hprod : IsTorus (CommGroupScheme.prod T U).toGrp := hT.tensor hU
  apply (groupUnramified_iff_of_isTorus (hprod.baseChange (K := K))).mpr
  exact IsSplitTorus.of_iso (C.mapIso (baseChangeTensorIso b T.toGrp U.toGrp) ≪≫
    baseChangeTensorIso c (B.obj T.toGrp) (B.obj U.toGrp)) (hsT.tensor hsU)

end Stabilization.Conventions

namespace Endoscopy.Global

open Langlands.Global Stabilization.Geometric Stabilization.Conventions

/-- The product of induced tori unramified at a finite place is unramified there. -/
theorem inducedTorusProductUnramified : InducedTorusProductUnramifiedStatement := by
  intro F _ _ T U v hT hU
  let K := AtPlace F (.inr v)
  let : ValuativeRel K := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField K := FiniteCompletion.isNonarchimedeanLocalField v
  exact groupUnramified_baseChanged_prod_of_isTorus (K := K) (T := T) (U := U)
    hT.isTorus hU.isTorus

end Endoscopy.Global

end Langlands
