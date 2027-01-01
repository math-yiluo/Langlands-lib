import Langlands.Stabilization.Local.WeightedPadic.IntegralFaces
import Langlands.Stabilization.Local.WeightedPadic.LeviApartmentExtensionProof
import Langlands.GroupScheme.Dynamic.ConnectedProof
import Langlands.GroupScheme.Rational.CentralizerRootSupport

/-! # Identifying the Levi and covering its parabolic charts -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe b
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {B : Type b} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {R : Finset B} {a : Submodule ℝ B}
  {D : ChamberFrame L R a} {i : T.toGrp ⟶ X.G} {t : T.toGrp ⟶ M.G}
  {d : ℕ} {f : B →ₗ[ℝ] V T} {A : BasedApartmentAction M.α t}
  {P : FixedCentralProjection t M.α A.σ d}

/-- All fixed central directions lift to the Levi flat. -/
def FullChamberFlat (A : BasedApartmentAction M.α t) (a : Submodule ℝ B)
    (f : B →ₗ[ℝ] V T) : Prop :=
  ∀ x ∈ relativeCentralDirections t, cocharacterRealCongr A.σ x = x → ∃ z : a, f z.val = x

namespace ProjectedChambers

variable (C : ProjectedChambers D i t f P) (H : FullChamberFlat A a f)

include C H

/-- A compatible chart determines a chamber. Its defining cocharacter
also presents the given Levi as an ambient centralizer. -/
theorem chamber_of_chart (J : LeviCoordinates X.α M.α) (hJ : J.chart.i = L.L.chart.i) :
    ∃ (U : ↥(parabolics R a)) (ζ : cocharacterLattice T),
      RealizesRootSet i f U.val ζ ∧
      (Dynamic.parabolic (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy J.incl ∧
      (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy
        (L.L.levi ≫ L.L.incl) := by
  have := X.D.reductive.smooth
  have := M.D.reductive.smooth
  obtain ⟨_, _, ζ, hζ, _, hp, hj⟩ := leviApartmentExtension J t C.leviMaximal A
  have he := leviMap_eq L J hJ
  rw [he, C.ambient] at hp hj
  have hroots := relativeRoots_centralizer_factor dynamicLie i t _ C.ambient ζ hj
  have hc : (1 : ℝ) ⊗ₜ[ℤ] ζ ∈ relativeCentralDirections t := by
    rw [mem_relativeCentralDirections, hroots]
    intro α hα
    rw [eval_tmul, hα.2, Int.cast_zero, mul_zero]
  obtain ⟨z, hz⟩ := H _ hc (by rw [cocharacterRealCongr_tmul, hζ])
  have hreg : IsRegular R a z.val := by
    refine ⟨z.property, ?_⟩
    intro r hr hne hzero
    obtain ⟨α, hα, rfl⟩ := (C.image r).mp hr
    rw [inner_apartmentRoot, hz, eval_tmul, one_mul, Int.cast_eq_zero] at hzero
    have hαM : α ∈ relativeRoots t := by rw [hroots]; exact ⟨hα, hzero⟩
    apply hne
    rw [restrictedRoot_eq_zero_iff_forall_inner]
    intro x hx
    rw [inner_apartmentRoot]
    exact (mem_relativeCentralDirections t _).mp (C.fixed_central ⟨x, hx⟩).1 α hαM
  refine ⟨⟨_, mem_parabolics_iff.mpr ⟨z.val, hreg, rfl⟩⟩, ζ, ?_, hp, hj⟩
  intro α hα
  change 0 < _ ↔ apartmentRoot f α ∈ posSet R z.val
  rw [mem_posSet, and_iff_right ((C.image _).mpr ⟨α, hα, rfl⟩), inner_apartmentRoot,
    hz, eval_tmul, one_mul, Int.cast_pos]

omit H in
/-- In an open chamber, the vanishing roots are precisely those that
restrict to zero on the Levi flat. -/
theorem pairing_zero_iff {U : ↥(parabolics R a)} {ξ : cocharacterLattice T}
    (hs : RealizesRootSet i f U.val ξ) {α : characterLattice T} (hα : α ∈ relativeRoots i) :
    latticePairing T α ξ = 0 ↔ restrictedRoot a (apartmentRoot f α) = 0 := by
  obtain ⟨x, hx, he⟩ := mem_parabolics_iff.mp U.property
  have hr : apartmentRoot f α ∈ R := (C.image _).mpr ⟨α, hα, rfl⟩
  have hp := hs α hα
  have hn := hs (-α) (relativeRootNegation F X.G X.D.reductive T i C.maximal α hα)
  rw [he, mem_posSet, and_iff_right hr] at hp
  rw [he, map_neg, LinearMap.neg_apply, neg_pos, apartmentRoot_neg, mem_posSet,
    and_iff_right (D.roots.neg_mem hr), inner_neg_left, neg_pos] at hn
  have hz : latticePairing T α ξ = 0 ↔ ⟪apartmentRoot f α, x⟫ = 0 := by
    rw [le_antisymm_iff, le_antisymm_iff (a := ⟪apartmentRoot f α, x⟫)]
    simp only [← not_lt, hp, hn]
  rw [hz]
  exact ⟨fun h => by_contra fun hne => hx.2 _ hr hne h,
    fun h => (restrictedRoot_eq_zero_iff_forall_inner _ _).mp h _ hx.1⟩

/-- Any cocharacter realizing a chamber has precisely the required centralizer. -/
theorem centralizer {U : ↥(parabolics R a)} {ξ : cocharacterLattice T}
    (hs : RealizesRootSet i f U.val ξ) :
    (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ i)).IsRepresentedBy
      (L.L.levi ≫ L.L.incl) := by
  have := X.D.reductive.smooth
  have := X.D.reductive.connectedSpace
  obtain ⟨V, ζ, hζ, _, hj⟩ := C.chamber_of_chart H L.L rfl
  have ht := C.maximal.isSplitSubtorus.1
  have he : Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ i) =
      Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i) := by
    apply le_antisymm
    · apply dynamicCentralizer_le_of_root_zero_imp dynamicConnected ht
      exact fun α hα => (C.pairing_zero_iff hs hα).trans (C.pairing_zero_iff hζ hα).symm |>.mp
    · apply dynamicCentralizer_le_of_root_zero_imp dynamicConnected ht
      exact fun α hα => (C.pairing_zero_iff hζ hα).trans (C.pairing_zero_iff hs hα).symm |>.mp
  rwa [he]

/-- A family of dynamic chamber models covers the compatible charts. -/
theorem covers {Q : ↥(parabolics R a) → SchemeParabolic X M (L.L.levi ≫ L.L.incl) L.L.z}
    {ν : ↥(parabolics R a) → cocharacterLattice T}
    (hQ : ∀ U, (Q U).IsDynamic (CommGroupScheme.groupHom (ν U) ≫ i))
    (hs : ∀ U, RealizesRootSet i f U.val (ν U))
    (J : LeviCoordinates X.α M.α) (hJ : J.chart.i = L.L.chart.i) :
    ∃ U, ∃ e : (Q U).P ≅ J.P, e.hom ≫ J.incl = (Q U).incl := by
  obtain ⟨U, _, hζ, hp, _⟩ := C.chamber_of_chart H J hJ
  exact ⟨U, (hQ U).iso_of_signs C.maximal (hs U) hζ J hp⟩

/-- One of the chamber models has the radical of the original chart. -/
theorem baseRadical {Q : ↥(parabolics R a) → SchemeParabolic X M (L.L.levi ≫ L.L.incl) L.L.z}
    {ν : ↥(parabolics R a) → cocharacterLattice T}
    (hQ : ∀ U, (Q U).IsDynamic (CommGroupScheme.groupHom (ν U) ≫ i))
    (hs : ∀ U, RealizesRootSet i f U.val (ν U)) :
    ∃ U, (Q U).points = L.L.chart.U := by
  obtain ⟨U, e, he⟩ := C.covers H hQ hs L.L rfl
  exact ⟨U, (Q U).points_eq L.L e he⟩

#check FullChamberFlat

end ProjectedChambers
end Langlands.Stabilization.Local.WeightedPadic
