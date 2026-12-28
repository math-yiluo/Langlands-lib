import Langlands.Endoscopy.Real.ProductRealRotationAlternatingPacket
import Langlands.Endoscopy.Real.RealEllipticOrientedRoot

/-! # A common source for the twisted expansion and the alternating packet -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal hiding matrix
open EllipticKilling EllipticSpin EllipticPlanes EllipticSplitting

variable {m : ℕ} {D F : Module.Dual ℂ (algebra m)}

private theorem realSpecial_iff (g : Spin m) :
    RealSpecial (vector m g) ↔ vector m ((realSymmetry m).onSpin g) = vector m g := by
  refine ⟨RealSpecial.fixed,fun h => ⟨isometry _,special _,fun i j => ?_⟩⟩
  rw [← (actions m).real, h]

theorem mem_specialOrbit_iff : F ∈ specialOrbit D ↔
    ∃ g : Spin m, RealSpecial (vector m g) ∧ ∀ T, F T = D (g • T) := by
  refine ⟨lift_specialOrbit,?_⟩
  rintro ⟨g,hg,he⟩
  exact ⟨_,hg,fun T => ⟨g • T,((realization m).mul g T).symm,he T⟩⟩

theorem mem_specialOrbit_self (D : Module.Dual ℂ (algebra m)) : D ∈ specialOrbit D :=
  mem_specialOrbit_iff.mpr ⟨1,(realSpecial_iff _).mpr (by rw [map_one]),fun T => by rw [one_smul]⟩

theorem specialOrbit_eq_of_mem (h : F ∈ specialOrbit D) : specialOrbit F = specialOrbit D := by
  obtain ⟨g,hg,he⟩ := lift_specialOrbit h
  ext L
  rw [mem_specialOrbit_iff,mem_specialOrbit_iff]
  constructor
  · rintro ⟨a,ha,hl⟩
    refine ⟨g * a,(realSpecial_iff _).mpr ?_,fun T => by rw [hl,he,mul_smul]⟩
    rw [map_mul,map_mul,map_mul,hg.fixed,ha.fixed]
  · rintro ⟨a,ha,hl⟩
    refine ⟨g⁻¹ * a,(realSpecial_iff _).mpr ?_,fun T => by rw [hl,he,mul_smul,smul_inv_smul]⟩
    rw [map_mul,map_inv,map_mul,map_mul,← pairedTranspose_vector,hg.fixed,pairedTranspose_vector,ha.fixed]

variable [NeZero m] {z : PairSigns m} {d : ℝˣ} {j : Chart d z} {J : ComplexChart j}
  {ρ : ℂ} {w : Fin m → ℕ} {g : Spin m} {q : cycles (diagram m)}

theorem CommonFrame.orbit_eq (h : CommonFrame ρ J w D g q) :
    specialOrbit D = specialOrbit (EllipticFrame.differential ρ J (fun i => (w i : ℝ))) := by
  obtain ⟨a,ha,he⟩ := h.1.2.2.2.1
  exact (specialOrbit_eq_of_mem (mem_specialOrbit_iff.mpr
    ⟨a,(realSpecial_iff _).mpr (by rw [ha]),he⟩)).symm

end Langlands.Endoscopy.Real.EllipticClifford

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
open EllipticCorner (alternating)
open EllipticClifford EllipticFrame EllipticKilling EllipticSpin
attribute [local instance] RotationDatum.galoisAction

variable {s : Shape} {m : ℕ} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {a : Move s}
  {k : s.I → ℕ} {C : Chamber s k} {d : ℝˣ} {e : Chart d z} {χ : RealWeil →* ℤˣ}
  {φ : OrthogonalSection m χ} {j : Chart d (alternating m)} {J : ComplexChart j}
  {L : Module.Dual ℂ (algebra m)}

universe u v w r
variable {D : RealData.{r} s} {x : RealSum} (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (E : ComplexChart e)

namespace Chamber

include h hx in
theorem stable_iff_last_zero (C : Chamber s k) (hn : s.NO = 2 * (m + 1)) :
    φ.Stable ↔ C.weight (chamberOrder hn none) = 0 := by
  rw [h.stable_iff_zero hx (C.ordered_spectrum hx)]
  simp only [ordered, Nat.cast_eq_zero]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨(_ | j),rfl⟩ := (chamberOrder hn).surjective i
    · exact hi
    exact False.elim ((C.descending_pos hn j).ne' hi)
  exact fun h0 => ⟨_,h0⟩

variable [NeZero m]

/-- A single alternating chart and source functional giving the common frame at
exactly the chamber weights, with the root selected by the rotation model chart. -/
def StableSource (C : Chamber s k) (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e)
    (J : ComplexChart j) (L : Module.Dual ℂ (algebra m)) : Prop :=
  stableWeight (C.descending hn) = C.weight ∘ chamberOrder hn ∧
    ∃ (g : Spin m) (q : EllipticSplitting.cycles (diagram m)),
      CommonFrame (orientedRoot E) J (C.descending hn) L g q

include h hx in
theorem stable_iff_source (C : Chamber s k) (hn : s.NO = 2 * (m + 1)) :
    φ.Stable ↔ ∃ (j : Chart d (alternating m)) (J : ComplexChart j) (L : Module.Dual ℂ (algebra m)),
      C.StableSource hn E J L := by
  rw [stable_iff_last_zero h hx C hn, ← stableWeight_descending_iff]
  constructor
  · intro hw
    obtain ⟨j',J',_⟩ := Frame.stable_alternating_chart E
    obtain ⟨L,_,j,J,g,q,hg⟩ := alternating_orbitFrame (C.descending_strictAnti hn)
      (C.descending_pos hn) (orientedRoot_sq E) (orientedRoot_star E) J'
    exact ⟨j,J,L,hw,g,q,hg⟩
  rintro ⟨j,J,L,hL⟩
  exact hL.1

variable {E}

theorem StableSource.stable (hL : C.StableSource hn E J L) : E.Stable J := by
  obtain ⟨g,q,hg⟩ := hL.2
  exact stable_of_commonFrame E J hg

theorem StableSource.orbit (hL : C.StableSource hn E J L) :
    specialOrbit L = signedOrbit (alternating m) (fun i => (C.descending hn i : ℝ)) := by
  obtain ⟨g,q,hg⟩ := hL.2
  rw [hg.orbit_eq,specialOrbit_differential_eq (orientedRoot_sq E) (orientedRoot_star E)]

end Chamber

namespace Frame

variable [NeZero m]
  {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {n : ℕ} (B : OrthogonalBlocks φ.toFull (Fin n))
  (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hind : LinearIndependent ℝ F.form) [μ.IsHaarMeasure]
  (ha : OrientedSpectrum φ (C.exponent a)) (M : F.RotationModel hc ht hn e)
  (hL : C.StableSource hn E J L)

local notation "ho" => OrderedPresentation.nonempty h hx ha hn
local notation "hs" => supportSigns_bijective (μ := μ) hc ht hP hind h hx ha M E
local notation "W" => alternatingPacket B e ho hs
local notation "ρ" => orientedRoot E

/-- Test the orbit of the common source functional against the oriented support
of a discrete series class in the model chart. -/
def SupportsSource (hn : s.NO = 2 * (m + 1)) (E : ComplexChart e) (L : Module.Dual ℂ (algebra m))
    (X : F.OrientedClasses.{u,v,w} μ φ) : Prop :=
  ∃ ξ : Index s → ℤ, OrientedSpectrum φ ξ ∧ F.weightLift ξ ∈ (F.classSupport μ φ X).val ∧
    L ∈ specialOrbit (rotationDifferential hn (orientedRoot E) E ξ)

include h hx ha M hP hind hL in
theorem inRotationCone_iff_mem_source (X : F.OrientedClasses.{u,v,w} μ φ) {ξ : Index s → ℤ}
    (hξ : OrientedSpectrum φ ξ) (hm : F.weightLift ξ ∈ (F.classSupport μ φ X).val) :
    InRotationCone hn ρ E X ↔ L ∈ specialOrbit (rotationDifferential hn ρ E ξ) := by
  have h0 := Chamber.stableWeight_descending_iff.mp hL.1
  have hr := orientedRoot_sq E
  have hreal := orientedRoot_star E
  constructor
  · intro hX
    have hz := (inRotationCone_iff_alternating hc ht hP hind h hx ha M E hr hreal h0 X).mp hX
    rw [specialOrbit_of_mem hc ht hP hind h hx ha M E hr hreal h0 X hξ hm,hz,← hL.orbit]
    exact mem_specialOrbit_self L
  · intro hmem
    rw [inRotationCone_iff_of_mem hc ht hP hind h hx ha M E hr hreal h0 X hξ hm,
      ← specialOrbit_eq_of_mem hmem,hL.orbit]
    exact alternating_cone (fun _ _ hij => Nat.cast_lt.mpr (C.descending_strictAnti hn hij))
      (fun i => Nat.cast_pos.mpr (C.descending_pos hn i))

include h hx ha M hP hind hL in
theorem inRotationCone_iff_supportsSource (X : F.OrientedClasses.{u,v,w} μ φ) :
    InRotationCone hn ρ E X ↔ SupportsSource hn E L X := by
  constructor
  · intro hX
    obtain ⟨ξ,hξ,hm⟩ := exists_supportExponent X
    exact ⟨ξ,hξ,hm,(inRotationCone_iff_mem_source h hx E hc ht hP hind ha M hL X hξ hm).mp hX⟩
  rintro ⟨ξ,hξ,hm,hl⟩
  exact (inRotationCone_iff_mem_source h hx E hc ht hP hind ha M hL X hξ hm).mpr hl

include h hx ha M hP hind hL in
theorem existsUnique_supportsSource :
    ∃! X : F.OrientedClasses.{u,v,w} μ φ, SupportsSource hn E L X := by
  have h0 := Chamber.stableWeight_descending_iff.mp hL.1
  have hr := orientedRoot_sq E
  have hreal := orientedRoot_star E
  simp_rw [← inRotationCone_iff_supportsSource h hx E hc ht hP hind ha M hL]
  exact existsUnique_inRotationCone hc ht hP hind h hx ha M E hr hreal h0

include hL in
theorem alternatingPacket_one_iff_source (X : F.OrientedClasses.{u,v,w} μ φ) :
    (W).pairing X = 1 ↔ SupportsSource hn E L X := by
  rw [← inRotationCone_iff_supportsSource h hx E hc ht hP hind ha M hL]
  exact alternatingPacket_one_iff B hc ht hP hind h hx ha M E (orientedRoot_sq E)
    (orientedRoot_star E) (Chamber.stableWeight_descending_iff.mp hL.1) X

end Frame

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
