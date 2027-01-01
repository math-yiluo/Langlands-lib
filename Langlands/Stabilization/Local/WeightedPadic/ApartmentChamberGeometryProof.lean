import Langlands.Stabilization.Local.WeightedPadic.ApartmentChamberGeometry
import Langlands.Stabilization.Local.WeightedPadic.ApartmentChamberWallProof
import Langlands.Stabilization.Local.WeightedPadic.ChamberCoverage

/-! # Assembling the rational chambers on a fixed apartment -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer
  BruhatTits.Cartan GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace ApartmentChambers
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ X.G}
  {t : T.toGrp ⟶ M.G} {n k d : ℕ} {A : BasedApartmentAction M.α t}
  {D : RationalApartmentMetric X.α i n} (U : RationalFixedApartment D A.σ k)
  (C : ChamberFrame L U.R (apartmentCenter t U.f))

/-- The Levi flat maps onto the full fixed center in the torus apartment. -/
theorem full : FullChamberFlat (M := M) A (apartmentCenter t U.f) U.f := by
  intro x hc hf
  obtain ⟨y, hy⟩ := (U.fixed x).mp hf
  exact ⟨⟨y, show U.f y ∈ relativeCentralDirections t by rwa [hy]⟩, hy⟩

/-- Evaluation on invariant characters identifies the frame projection
with any realization of the fixed central projection. -/
theorem project_eq (hp : ∀ χ y, C.pair χ y = restrictionEvaluation t (U.f y.val) χ.val)
    (P : FixedCentralProjection t M.α A.σ d) (l : rationalCharacters M.G →+ ℝ) :
    U.f (C.project l).val = P.project l := by
  obtain ⟨y, hy⟩ := full U _ (P.central l) (P.fixed l)
  have he : C.project l = y := by
    apply C.separates
    intro χ
    rw [C.evaluate, hp, hy, P.evaluate]
  rw [he, hy]

end ApartmentChambers

set_option backward.isDefEq.respectTransparency false in
/-- Use integral cocharacters for the scheme models and the common face of
each adjacent pair for the wall test. -/
theorem apartmentChamberGeometry : ApartmentChamberGeometryStatement := by
  intro F _ _ _ _ X M L T i t ht h A n k D U
  have hext := leviApartmentExtension L.L t ht A
  dsimp only at hext
  rw [h] at hext
  have hi := hext.1
  obtain ⟨C, hp, ho⟩ := apartmentChamberFrame L t ht h A D U
  let := ht.isSplitSubtorus.mono
  obtain ⟨d, hd, hper⟩ := characterRestrict_periodic M.D.finiteOrder
  obtain ⟨⟨P⟩, _⟩ := fixedCentralProjection t M.D.reductive ht M.α A.σ A.g A.compat d hd hper
  have hr : ApartmentRootImage i U.f U.R := by
    intro x
    rw [apartmentRoot_eq U.pair]
    exact U.mem x
  have R : ProjectedChambers C i t U.f P :=
    ⟨hi, ht, h, hr, hd, ⟨A.g, A.compat⟩,
      fun m => ApartmentChambers.project_eq U C hp P (localHeight M.G m).toAdd⟩
  let a := apartmentCenter t U.f
  have H := ApartmentChambers.full U
  choose z ν _ _ hc hf ha hs using fun S : ↥(parabolics U.R a) =>
    R.face (parabolics_subset_faces _ _ S.property)
  have hj (S : ↥(parabolics U.R a)) := R.centralizer H (U := S) (hs S)
  choose Q hQ using fun S => SchemeParabolic.exists_dynamic L h (hc S) (ha S) (hj S)
  obtain ⟨base, hb⟩ := R.baseRadical H hQ hs
  let G : ChamberGeometry C i t U.f := {
    maximal := hi
    leviMaximal := ht
    image := hr
    pair := hp
    base := base
    P := Q
    baseRadical := hb
    distinct := SchemeParabolic.IsDynamic.injective hQ hi hr hs
    covers := fun J he _ => R.covers H hQ hs J he
    chambers := R.chambers
    contracts := fun _ hm hfm _ S he u => R.contracts hm hfm he (hs S) (hQ S) u
    ξ := ν
    signs := hs
    radical := fun S _ hu => (hQ S).points ▸ hu
    wall := fun S S' v hv => apartmentChamberWall L t ht h A D U C ho R.face
      S S' v hv (ν S) (hf S) (hj S) }
  exact ⟨⟨C, G, ho, d, P, R, hQ, hf, hj⟩⟩

end Langlands.Stabilization.Local.WeightedPadic
