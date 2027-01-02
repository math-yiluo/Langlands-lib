import Langlands.Stabilization.Local.WeightedPadic.ApartmentFaceSource
import Langlands.Stabilization.Local.WeightedPadic.CompositeSourceLeviProof
import Langlands.Stabilization.Local.WeightedPadic.IntermediateSourceProof
import Langlands.Stabilization.Local.WeightedPadic.IntermediateApartmentLeviProof
import Langlands.Stabilization.Local.WeightedPadic.PrimitiveLevi
import Langlands.Stabilization.Local.WeightedPadic.SemistandardCompactProof

/-! # Compatible source coordinates at a centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace ApartmentFaceSource
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X Y N : SourceSpace F} (P : SourceLevi X N)
  (L : SourceLevi X Y) {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {s : T.toGrp ⟶ Y.G} {H : Subgroup (rationalPoints Y.G)}

set_option backward.isDefEq.respectTransparency false in
private theorem inner (hz : L.L.z = P.L.z) (l : N.G ⟶ Y.G)
    (hl : l ≫ L.L.levi ≫ L.L.incl = P.L.levi ≫ P.L.incl)
    (hH : SemistandardCompact s H) :
    ∃ Q : LeviCoordinates Y.α N.α, L.L.Nested Q P.L ∧ Q.levi ≫ Q.incl = l := by
  let j := L.L.levi ≫ L.L.incl
  have hj : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨L.L.leviClosed.mono_overHom, rfl⟩
  let : Mono j.hom.hom := hj.1
  have htwist : N.α.hom ≫ l = l ≫ (adjointAt Y.α 1).hom := by
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id]
    apply hj.hom_ext
    unfold j
    rw [Category.assoc, hl, P.L.twist, Category.assoc l, L.L.twist, hz, ← Category.assoc l, hl]
  obtain ⟨ξ, _, hξ, hp⟩ := P.L.exists_invariantCocharacter
  have hm : (Dynamic.centralizer (ξ ≫ P.L.levi ≫ P.L.incl)).IsRepresentedBy
      (P.L.levi ≫ P.L.incl) :=
    ⟨P.L.leviClosed.mono_overHom,
      (P.L.rational.centralizer_eq_of_dynamicParabolic X.D.reductive ξ hp).symm⟩
  have hc : (Dynamic.centralizer (ξ ≫ l)).IsRepresentedBy l := by
    rw [Dynamic.centralizer_eq_comap_of_mono _ j, Category.assoc, show l ≫ j = _ from hl]
    exact hj.comap_of_comp hm l hl
  obtain ⟨A⟩ := twistedParabolicModel l _ Y.D.reductive hc
  have hfix (m : rationalPoints N.G) :
      (ξ ≫ l) ≫ (adjointAt Y.α (rationalPoints.map l m * 1)).hom = ξ ≫ l := by
    have hm' : rationalPoints.map l m ∈ (Dynamic.centralizer (ξ ≫ l)).rationalPoints := by
      rw [SubgroupFunctor.rationalPoints_eq_range hc]
      exact ⟨m, rfl⟩
    rw [mul_one, adjointAt, Iso.trans_hom, ← Category.assoc]
    rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id] at htwist
    rw [Category.assoc ξ l Y.α.hom, ← htwist, ← Category.assoc, hξ]
    exact Dynamic.comp_innerIso_hom_eq_of_mem_centralizer _ hm'
  let B := A.toSchemeParabolic (X := Y) (M := N) htwist hfix
  let Q := B.toCoordinates H hH.maximal.1 hH.maximal.2.1
  have hQ : Q.levi ≫ Q.incl = l := B.inclusion
  refine ⟨Q, ⟨by rw [hQ, hl], ?_⟩, hQ⟩
  intro m
  rw [P.L.origin, L.L.origin, Q.origin, show Q.z = 1 from rfl, mul_one,
    P.L.points, L.L.points, Q.points, hQ, hz, ← hl]
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

end ApartmentFaceSource

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Factor the given Levi map through the dynamic centralizer of the face,
then choose compatible measures on the two resulting charts. -/
theorem apartmentFaceSource : ApartmentFaceSourceStatement := by
  intro F _ _ _ _ _ X N P T i t hi ht K hK ζ hc hf
  let ψ := CommGroupScheme.groupHom ζ ≫ i
  have hfix : ψ ≫ (adjointAt X.α P.L.z).hom = ψ := by
    have he : ψ = (CommGroupScheme.groupHom ζ ≫ t) ≫ P.L.levi ≫ P.L.incl := by
      rw [Category.assoc, ht]
    rw [he, Category.assoc, ← P.L.twist, ← Category.assoc, hf]
  obtain ⟨Y, L, hz, hp, hm⟩ := Generation.Support.measured_levi X P.L.z ψ hfix
  let j := L.L.levi ≫ L.L.incl
  have hj : (Dynamic.centralizer ψ).IsRepresentedBy j := ⟨L.L.leviClosed.mono_overHom, hm⟩
  have hle : SubgroupFunctor.range (P.L.levi ≫ P.L.incl) ≤ Dynamic.centralizer ψ := by
    have h := Dynamic.centralizer_le_comap (CommGroupScheme.groupHom ζ ≫ t) (P.L.levi ≫ P.L.incl)
    rw [Dynamic.centralizer_eq_top_of_isCentral _ hc, Category.assoc, ht] at h
    intro V x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact h V (Subgroup.mem_top y)
  let l := hj.factorHom _ hle
  have hl : l ≫ j = P.L.levi ≫ P.L.incl := hj.factorHom_comp _ hle
  let s := t ≫ l
  have hs : s ≫ j = i := by rw [show s = t ≫ l from rfl, Category.assoc, hl, ht]
  have hmax : IsMaximalSplitTorus s := IsMaximalSplitTorus.of_comp L.L.leviClosed (by change IsMaximalSplitTorus (s ≫ j); rwa [hs])
  obtain ⟨H, hH, _⟩ := semistandardCompact Y.D.reductive s hmax
  obtain ⟨Q, hn, hq⟩ := ApartmentFaceSource.inner P L hz l hl hH
  obtain ⟨D, d, hL, hQ⟩ := intermediateSource P L.L Q hn
  obtain ⟨L', _, _, hli, hlj, hlu, hlk⟩ := hL K hK.maximal.1 (hK.factor L.L)
  obtain ⟨Q', _, _, hqi, hqj, _, _⟩ := hQ H hH.maximal.1 (hH.factor Q)
  refine ⟨_, L', Q', s, ⟨?_, ?_⟩, hmax, ?_, ?_, ?_, ?_, hlk⟩
  · rw [hqi, hli, hn.inclusion]
  · intro m
    rw [hlj, hqj, hn.point]
  · rw [hqi, hq]
  · rw [hli]
    exact hs
  · rw [hli]
    exact hj
  · rw [hlu, L.L.range, ← SubgroupFunctor.rationalPoints_range,
      Dynamic.range_comp_radical_eq_unipotent_of_reductive X.D.reductive ψ L.L.incl
        ⟨L.L.parabolic.isClosedSubgroup.mono_overHom, hp⟩ _ L.L.unipotent.1]

end Langlands.Stabilization.Local.WeightedPadic
