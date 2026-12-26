import Langlands.Endoscopy.Weighted.RaoChart
import Langlands.Endoscopy.Weighted.RaoDensityProof

/-! # Proof of the compact coordinates for the unipotent integral -/

noncomputable section
open Classical Filter Topology MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj ENNReal Pointwise

namespace Langlands.Endoscopy.Weighted.Unramified

universe t m

attribute [local instance] radicalTop radicalMeasurable

section Lemmas

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)}

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : ProperSpace F :=
  .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

namespace RaoData

variable {R : RadicalOrbit F S} (D : RaoData.{t,m} R)

/-- The function in additive coordinates evaluates `h` at `a(b) * (ξ(x) * n)`,
where `((x, z), n)` corresponds to `w`. -/
theorem u_eq (b : Torus F I) (y : D.Y) (w : D.J → F) :
    D.u b y w = D.h (y, (R.a b : rationalPoints R.G) *
      ((D.ξ (D.e.symm w).1.1 : rationalPoints R.G) * (D.e.symm w).2.val)) := by
  simp only [u, Subgroup.coe_mul, mul_assoc]

variable [IsTopologicalGroup (rationalPoints R.G)]

omit D in
/-- The shift is a homomorphism of topological groups. Continuity at one gives continuity. -/
theorem continuous_shift
    (hR : ContinuousAt (fun b : Torus F I => (R.a b : rationalPoints R.G)) 1) :
    Continuous fun b : Torus F I => (R.a b : rationalPoints R.G) :=
  continuous_of_continuousAt_one ((RationalPoint.levi R.χ).subtype.comp R.a) hR

/-- The argument of `h` in `u_eq`, together with the compact parameter, depends
continuously on all variables jointly. -/
theorem continuous_argument :
    Continuous fun w : Torus F I × D.Y × (D.J → F) =>
      (w.2.1, (R.a w.1 : rationalPoints R.G) *
        ((D.ξ (D.e.symm w.2.2).1.1 : rationalPoints R.G) * (D.e.symm w.2.2).2.val)) := by
  have hφ : Continuous fun p : (D.α → F) × RationalPoint.unipotent R.χ =>
      (D.ξ p.1 : rationalPoints R.G) * p.2.val := D.closed.continuous
  have hp : Continuous fun w : Torus F I × D.Y × (D.J → F) =>
      ((D.e.symm w.2.2).1.1, (D.e.symm w.2.2).2) :=
    ((continuous_fst.comp continuous_fst).comp (D.inverse.comp (continuous_snd.comp
      continuous_snd))).prodMk (continuous_snd.comp (D.inverse.comp (continuous_snd.comp
      continuous_snd)))
  have h1 : Continuous fun w : Torus F I × D.Y × (D.J → F) => (R.a w.1 : rationalPoints R.G) :=
    (continuous_shift D.shift).comp continuous_fst
  have h2 := hφ.comp hp
  have h3 : Continuous fun w : Torus F I × D.Y × (D.J → F) => w.2.1 :=
    continuous_fst.comp continuous_snd
  exact h3.prodMk (h1.mul h2)

/-- The box given the section data of the square root density. -/
theorem exists_box (hsec : RaoSectionDataStatement.{t}) (T₀ : Set (D.α → F))
    (L₀ : Set (RationalPoint.unipotent R.χ)) (hT₀ : IsCompact T₀) (hL₀ : IsCompact L₀) :
    ∃ C : D.Box, T₀ ⊆ C.T ∧ L₀ ⊆ C.L := by
  obtain ⟨md, values, sν, onOrbit, mass, hT⟩ :=
    hsec D.dx D.τ D.O D.P D.isOpen D.nonzero D.dilation D.point
  obtain ⟨U, hU, hU1⟩ := exists_compact_mem_nhds (1 : Torus F I)
  -- The compact set `A⁻¹ * B` of the group contains `ξ(x) * n` whenever
  -- `h(y, a(b) * ξ(x) * n) ≠ 0` for some `b ∈ U`.
  set φ : (D.α → F) × RationalPoint.unipotent R.χ → rationalPoints R.G :=
    fun p => (D.ξ p.1 : rationalPoints R.G) * p.2.val
  set A : Set (rationalPoints R.G) := (fun b => (R.a b : rationalPoints R.G)) '' U
  have hAc : IsCompact A := hU.image (continuous_shift D.shift)
  set B : Set (rationalPoints R.G) := Prod.snd '' tsupport D.h
  have hBc : IsCompact B := D.compact.image continuous_snd
  set Q := φ ⁻¹' (A⁻¹ * B)
  have hQc : IsCompact Q := D.closed.isCompact_preimage (hAc.inv.mul hBc)
  set T := T₀ ∪ Prod.fst '' Q
  set L := L₀ ∪ Prod.snd '' Q
  have hTc : IsCompact T := hT₀.union (hQc.image continuous_fst)
  have hLc : IsCompact L := hL₀.union (hQc.image continuous_snd)
  obtain ⟨hdens, K, hK, hbound, hsections⟩ := hT T hTc
  set W := insert 0 (D.e '' ((T ×ˢ K) ×ˢ L))
  have hWc : IsCompact W := (((hTc.prod hK).prod hLc).image D.forward).insert 0
  refine ⟨{
      T := T, K := K, L := L, W := W, compactT := hTc, compactK := hK,
      compactL := hLc, compactW := hWc, nonempty := ⟨0, Set.mem_insert _ _⟩,
      inside := fun x hx z hz n hn =>
        Set.mem_insert_of_mem _ ⟨((x, z), n), ⟨⟨hx, hz⟩, hn⟩, rfl⟩,
      bound := hbound, sections := hsections, density := hdens, sν := sν, mass := mass,
      md := md, values := values, onOrbit := onOrbit, lc := ?_, support := ?_ },
    Set.subset_union_left, Set.subset_union_left⟩
  · intro y z
    filter_upwards [D.continuous_argument.continuousAt.eventually
      (D.smooth.eventually_eq _)] with w hw
    exact (D.u_eq _ _ _).trans (hw.trans (D.u_eq 1 y z).symm)
  · filter_upwards [hU1] with b hb
    intro y x n hne
    have hmem : (y, ((R.a b * D.ξ x : RationalPoint.levi R.χ) : rationalPoints R.G) * n.val) ∈
        tsupport D.h := subset_tsupport _ hne
    have hxn : (x, n) ∈ Q := by
      refine Set.mem_mul.2 ⟨(R.a b : rationalPoints R.G)⁻¹, ?_, _, ⟨_, hmem, rfl⟩, ?_⟩
      · exact Set.mem_inv.2 (by rw [inv_inv]; exact ⟨b, hb, rfl⟩)
      · simp [φ, mul_assoc]
    exact ⟨Or.inr ⟨_, hxn, rfl⟩, Or.inr ⟨_, hxn, rfl⟩⟩

end RaoData

end Lemmas

/-- The compact coordinates exist, given the section data of the square root density. -/
theorem raoChart_of_sectionData (hsec : RaoSectionDataStatement.{t}) :
    RaoChartStatement.{t,m} := by
  intro I _ F _ _ _ _ S R _ D T₀ L₀ hT₀ hL₀
  exact D.exists_box hsec T₀ L₀ hT₀ hL₀

/-- Compact boxes exist for every parametrization of the unipotent integral and every
pair of prescribed compact regions. -/
theorem raoChartStatement : RaoChartStatement.{t,m} :=
  raoChart_of_sectionData raoSectionData

end Langlands.Endoscopy.Weighted.Unramified
