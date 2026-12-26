import Langlands.LinearAlgebra.GMFamilyRootRestriction
import Langlands.Endoscopy.Weighted.OrdinarySplitting
import Langlands.Endoscopy.Weighted.UnitDeformation
import Langlands.Endoscopy.Weighted.ParabolicFacesProof
import Langlands.Endoscopy.Weighted.BasisRestrictionProof

/-! # Levi indices and signed coefficients of a deformed unit integral -/

noncomputable section
open Classical Module MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted
open GMFamily GMFamily.RootRestriction BasisRestriction ChamberWeight Unramified LogGerm
universe t e v w u

variable {ι : Type u} [Fintype ι] [SemilatticeSup ι] [OrderBot ι]
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : LeviSpaces ι E} {L H : ι}

namespace LeviRootRow

def segment (L H : ι) : Finset ι := Finset.univ.filter (fun R => L ≤ R ∧ R ≤ H)

omit [OrderBot ι] in
@[simp] theorem mem_segment {R : ι} : R ∈ segment L H ↔ L ≤ R ∧ R ≤ H := by
  simp [segment]

omit [FiniteDimensional ℝ E] in
/-- The root arrangement of the upper Levi also realizes every interval ending there. -/
theorem subinterval (T : LeviRootRow A H)
    (joins : ∀ i j, A.flat (i ⊔ j) = A.flat i ⊓ A.flat j) (hle : L ≤ H) :
    leviSpaces T.R (A.flat L) = (segment L H).image A.flat := by
  have hL := ((mem_leviSpaces_iff T.root T.levi _).mp (T.mem.mpr hle)).2
  ext U
  rw [mem_leviSpaces_iff T.root hL]
  constructor
  · rintro ⟨hu, hu'⟩
    have h : U ∈ leviSpaces T.R (A.flat ⊥) := (mem_leviSpaces_iff T.root T.levi _).mpr
      ⟨hu.trans (A.antitone bot_le), hu'⟩
    rw [T.interval] at h
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp h
    refine Finset.mem_image.mpr ⟨R, mem_segment.mpr ⟨?_, (Finset.mem_filter.mp hR).2⟩, rfl⟩
    exact sup_eq_right.mp (A.injective ((joins L R).trans (inf_eq_right.mpr hu)))
  · intro h
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hr, hr'⟩ := mem_segment.mp hR
    exact ⟨A.antitone hr, ((mem_leviSpaces_iff T.root T.levi _).mp (T.mem.mpr hr')).2⟩

end LeviRootRow

namespace BasisRestriction

/-- Isometries preserve the ordered moment on a flat. -/
theorem onFlat_map {E' : Type e} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] (φ : E →ₗᵢ[ℝ] E') (V : Submodule ℝ E)
    {Ω : Type} [Fintype Ω] (x : Ω → E) (z : Ω → ℂ) :
    onFlat (mapSub (φ := φ) V) (φ ∘ x) z = onFlat V x z := by
  unfold onFlat
  rw [← (mapEquiv (φ := φ) V).finrank_eq]
  simp only [Function.comp_apply, mem_mapSub_iff]
  unfold moment
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [show gramVolume ((φ ∘ x) ∘ f) = gramVolume (x ∘ f) from
    gramVolume_map (φ := φ) (x ∘ f)]

omit [FiniteDimensional ℝ E] in
/-- Only the nonzero vectors of a flat contribute to its moment. -/
theorem onFlat_fibers {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (V : Submodule ℝ E)
    (q : Ω → Ω') (x : Ω' → E) (z : Ω → ℂ) (w : Ω' → ℂ)
    (h : ∀ j, x j ∈ V → x j ≠ 0 → (∑ i with q i = j, z i) = w j) :
    onFlat V (x ∘ q) z = onFlat V x w := by
  unfold onFlat
  rw [groupMoment E Ω Ω' q]
  unfold moment
  congr 1
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hvol : gramVolume (x ∘ f) = 0
  · simp [hvol]
  have hi := (gramVolume_ne_zero_iff _).mp hvol
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  trans ∑ i with q i = f k, if x (f k) ∈ V then z i else 0
  · refine Finset.sum_congr rfl fun i hi' => ?_
    rw [Function.comp_apply, (Finset.mem_filter.mp hi').2]
  by_cases hv : x (f k) ∈ V
  · simpa only [ite_eq_left hv] using h (f k) hv (hi.ne_zero k)
  · simp [hv]

end BasisRestriction

namespace Unramified.UnitDeformation
open LeviRootRow
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
  {G : Type t} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {X : Type v} {B : TwistedSpace G X}
  {Z : Subgroup G} {dg : Measure G} {U : TwistedUnit B} {P : MovingOrbit F I B Z}
  {M : OrbitMeasure dg Z} {D : UnitDeformation.{t,e,v} S P U M} {T : LeviRootRow A H}

/-- Realize the common Levi diagram inside the Euclidean space of an integral.
The roots in the diagram are restrictions of the roots used for the integral. -/
structure LeviEmbedding (D : UnitDeformation.{t,e,v} S P U M) (T : LeviRootRow A H) (L : ι) where
  φ : E →ₗᵢ[ℝ] D.E
  roots : restrictRoots φ D.Φ = T.R
  start : D.a = mapSub (φ := φ) (A.flat L)
  hle : L ≤ H
  joins : ∀ i j, A.flat (i ⊔ j) = A.flat i ⊓ A.flat j

namespace LeviEmbedding
variable (b : LeviEmbedding D T L)

include b in
theorem indices : leviSpaces D.Φ D.a =
    (segment L H).image (fun R => mapSub (φ := b.φ) (A.flat R)) := by
  rw [b.start, leviSpaces_mapSub (φ := b.φ) (fun _ h => neg_mem_rootSet D.roots h),
    b.roots, T.subinterval b.joins b.hle, Finset.image_image]
  rfl

/-- Index the terms of the integral by the actual intermediate Levis. -/
def equiv : ↥(segment L H) ≃ ↥(leviSpaces D.Φ D.a) :=
  Equiv.ofBijective (fun R => ⟨mapSub (φ := b.φ) (A.flat R), by
    rw [b.indices]
    exact Finset.mem_image.mpr ⟨R, R.prop, rfl⟩⟩) (by
    constructor
    · intro R R' h
      exact Subtype.ext (A.injective (mapSub_injective (φ := b.φ) (congrArg Subtype.val h)))
    · rintro ⟨V, hV⟩
      rw [b.indices] at hV
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hV
      exact ⟨⟨R, hR⟩, rfl⟩)

theorem normal_eq (R : segment L H) :
    normal D.a (b.equiv R).val =
      mapSub (φ := b.φ) (A.relative R ⊓ (A.relative L)ᗮ) := by
  change D.a ⊓ (mapSub (φ := b.φ) (A.flat R))ᗮ = _
  rw [b.start, mapSub_inf_orthogonal, A.relative_inf_orthogonal_relative]

variable {Ω : Type} [Fintype Ω] {x : Ω → E} {χ : Ω → I → ℤ} {c : Ω → ℝ}

/-- Label the directions of the moving integral by the signed root list.
Coefficients over a nonzero projected vector are added in its fiber. -/
structure RootMap (b : LeviEmbedding D T L) (x : Ω → E) (χ : Ω → I → ℤ) (c : Ω → ℝ) where
  q : D.Ω → Ω
  projects : ∀ i, x (q i) = (restrictedRoot (A.flat L) (res b.φ (D.α i)) : E)
  chars : ∀ i, x (q i) ≠ 0 → D.χ i = χ (q i)
  factors : ∀ j, x j ≠ 0 → c j = ∑ i with q i = j, D.c i

variable {b} (p : b.RootMap x χ c)

omit [Fintype Ω] in
theorem RootMap.directions_eq : directions D.a D.α = b.φ ∘ (x ∘ p.q) := by
  rw [b.start]
  funext i
  simp only [directions, Function.comp_apply, p.projects, coe_restrictedRoot_mapSub]

include p in
/-- Compare the signed integral coefficient with the ordered moment, for every
point of the torus and every intermediate Levi, including the starting Levi. -/
theorem RootMap.coefficient_eq (R : segment L H) (a : Torus F I) :
    (D.coefficient (b.equiv R)).value a =
      onFlat (A.relative R ⊓ (A.relative L)ᗮ) x (BasisRestriction.weight χ c a) := by
  rw [coefficient, signedBasis D.E D.Ω I _ _ D.c D.χ S _ F, b.normal_eq,
    p.directions_eq, onFlat_map]
  apply onFlat_fibers
  intro j _ hj
  rw [BasisRestriction.weight, p.factors j hj, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hq := (Finset.mem_filter.mp hi).2
  simp only [BasisRestriction.weight, p.chars i (by rwa [hq]), hq]

end LeviEmbedding
end Unramified.UnitDeformation
end Langlands.Endoscopy.Weighted
