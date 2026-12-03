import Langlands.HarmonicAnalysis.UnitConjugation.CartanCompactParameters
import Langlands.HarmonicAnalysis.UnitConjugation.CenterDecomposition
import Langlands.HarmonicAnalysis.UnitConjugation.FiniteRegularCartanClasses
import Langlands.HarmonicAnalysis.UnitConjugation.NormalizedOrbitalGermBound

/-! # Annulus representatives of regular points on compact sets -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function Module Set _root_.Topology

universe u v

variable (F : Type u) [NontriviallyNormedField F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] [ProperSpace F] [CharZero F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [IsModuleTopology F A]

/-- The regular part of a compact set in a noncommutative algebra is covered by
conjugates of central translates of bounded dilates of one compact set off the
central nilpotent translates. -/
def CartanAnnulusCoverStatement (π : Fˣ) (K : Set A) : Prop :=
  have := ‹IsSemisimpleRing A›
  have := ‹IsModuleTopology F A›
  have := ‹CharZero F›
  have := ‹FiniteDimensional F A›
  have := ‹ProperSpace F›
  have := ‹IsNonarchimedeanLocalField F›
  ‖(π : F)‖ < 1 → IsCompact K → (∃ a b : A, a * b ≠ b * a) →
  ∃ P : Set A, IsCompact P ∧
    (∀ y ∈ P, ∀ z ∈ Subalgebra.center F A, ¬ IsNilpotent (y - z)) ∧
    ∀ y ∈ K, y ∈ regularSet F A →
      ∃ (s : Fˣ), ‖(s : F)‖ ≤ 1 ∧ ∃ a ∈ P, ∃ z ∈ Subalgebra.center F A,
        ∃ g : Aˣ, y = conjugationHomeomorph g ((s : F) • a + z)

set_option maxHeartbeats 1300000 in
theorem cartanAnnulusCover (π : Fˣ) (K : Set A) : CartanAnnulusCoverStatement F π K := by
  classical
  intro hπ hK hNoncomm
  have : ProperSpace A := FiniteDimensional.proper F A
  have : CompleteSpace F := complete_of_proper
  let V := centerOrthogonal F A
  let C (x : A) := Subalgebra.centralizer F ({x} : Set A)
  let proj := (centerDecomposition F A).symm
  have hProj : Continuous proj := proj.continuous
  have hVc : IsClosed (V : Set A) := V.closed_of_finiteDimensional
  have hOne (x : A) (hx : x ∈ regularSet F A) :
      ∃ P : Set A, IsCompact P ∧
        (∀ y ∈ P, ∀ z ∈ Subalgebra.center F A, ¬ IsNilpotent (y - z)) ∧
        ∀ (y : C x) (g : Aˣ), conjugationHomeomorph g (y : A) ∈ K → (y : A) ∈ regularSet F A →
          ∃ (s : Fˣ), ‖(s : F)‖ ≤ 1 ∧ ∃ a ∈ P, ∃ z ∈ Subalgebra.center F A, (y : A) = (s : F) • a + z := by
    obtain ⟨_,_,hComm,hRed⟩ := regularCentralizerStructure F A x hx
    let : IsReduced (C x) := hRed
    obtain ⟨Q,hQ,hQk⟩ := exists_compact_cartanParameters F (C x) hComm K hK
    let a (y : C x) : A := (proj (y : A)).2.val
    let z (y : C x) : A := (proj (y : A)).1.val
    have hZ (y : C x) : z y ∈ Subalgebra.center F A := (proj (y : A)).1.property
    have ha (y : C x) : a y ∈ V := (proj (y : A)).2.property
    have hSplit (y : C x) : z y + a y = (y : A) := centerDecomposition_symm_add (F := F) (A := A) (y : A)
    have haC (y : C x) : a y ∈ C x := by
      have h : a y = (y : A) - z y := by
        rw [← hSplit y]
        abel
      rw [h]
      exact (C x).sub_mem y.property (Subalgebra.center_le_centralizer F _ (hZ y))
    have haCont : Continuous a := continuous_subtype_val.comp (hProj.comp continuous_subtype_val).snd
    obtain ⟨b,hb⟩ := hQ.exists_bound_of_continuousOn haCont.continuousOn
    let r := max b 1
    have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
    let P := ((Metric.closedBall (0 : A) r ∩ (V : Set A)) ∩ (C x : Set A)) ∩
      {y | r * ‖(π : F)‖ ≤ ‖y‖}
    have hP : IsCompact P := (((isCompact_closedBall _ _).inter_right hVc).inter_right
      (Set.isClosed_centralizer {x})).inter_right (isClosed_le continuous_const continuous_norm)
    refine ⟨P,hP,?_ ,?_⟩
    · intro y hy Z hZ₀ hNil
      have hyV : y ∈ V := hy.1.1.2
      let yC : C x := ⟨y,hy.1.2⟩
      let ZC : C x := ⟨Z, Subalgebra.center_le_centralizer F _ hZ₀⟩
      have hn : IsNilpotent (yC - ZC) := (IsNilpotent.map_iff (f := (C x).val) Subtype.val_injective).mp hNil
      have hyZ : y = Z := congrArg Subtype.val (sub_eq_zero.mp hn.eq_zero)
      have hy0 : y = 0 := eq_zero_of_mem_center_of_mem_centerOrthogonal (hyZ ▸ hZ₀) hyV
      have hPos : 0 < r * ‖(π : F)‖ := mul_pos hr (norm_pos_iff.mpr (Units.ne_zero π))
      have hLower : r * ‖(π : F)‖ ≤ ‖y‖ := hy.2
      rw [hy0, norm_zero] at hLower
      exact hPos.not_ge hLower
    · intro y g hyK hyR
      have hY := hQk y g hyK
      have hAr : ‖a y‖ ≤ r := (hb _ hY).trans (le_max_left _ _)
      have ha0 : a y ≠ 0 := by
        intro h
        have hyZ : z y = (y : A) := by simpa only [h,add_zero] using hSplit y
        have hyCent : (y : A) ∈ Subalgebra.center F A := hyZ ▸ hZ y
        obtain ⟨u,v,huv⟩ := hNoncomm
        let yCentralizer := Subalgebra.centralizer F ({(y : A)} : Set A)
        have hCom := (regularCentralizerStructure F A (y : A) hyR).2.2.1
        let uC : yCentralizer := ⟨u, (IdempotentCentralizer.mem_centralizer_singleton_iff F).mpr
          ((Subalgebra.mem_center_iff.mp hyCent) u).symm⟩
        let vC : yCentralizer := ⟨v, (IdempotentCentralizer.mem_centralizer_singleton_iff F).mpr
          ((Subalgebra.mem_center_iff.mp hyCent) v).symm⟩
        exact huv (congrArg Subtype.val (hCom uC vC))
      obtain ⟨n,d,hdl,hdu,hdy⟩ := exists_pow_smul_from_annulus (Units.ne_zero π) hπ hr ha0 hAr
      let s := π ^ n
      have hs : (s : F) = (π : F) ^ n := Units.val_pow_eq_pow_val _ _
      have hdV : d ∈ V := (Submodule.smul_mem_iff V (pow_ne_zero _ (Units.ne_zero π))).mp
        (hdy.symm ▸ ha y)
      have hdC : d ∈ C x := (Submodule.smul_mem_iff (C x).toSubmodule (pow_ne_zero _ (Units.ne_zero π))).mp
        (hdy.symm ▸ haC y)
      have hdP : d ∈ P := ⟨⟨⟨Metric.mem_closedBall.mpr (by simpa using hdu),hdV⟩,hdC⟩,hdl.le⟩
      refine ⟨s,?_,d,hdP,z y,hZ y,?_⟩
      · rw [hs,norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hπ.le
      · rw [hs,hdy,add_comm,hSplit]
  obtain ⟨S,hS,hCover⟩ := finiteRegularCartanClasses F A
  choose P hP hOff hNorm using fun i : S => hOne i.val (hS i.val i.property)
  refine ⟨⋃ i : S, P i, isCompact_iUnion hP, ?_, ?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact hOff i y hi
  · intro y hyK hy
    obtain ⟨x,⟨hx,g,hg⟩,_⟩ := hCover y hy
    let i : S := ⟨x,hx⟩
    let t : C i.val := ⟨conjugationHomeomorph g y, (IdempotentCentralizer.mem_centralizer_singleton_iff F).mpr hg.eq⟩
    have ht : (t : A) ∈ regularSet F A := (conj_mem_regularSet_iff F g y).mpr hy
    have hy' : conjugationHomeomorph g⁻¹ (t : A) = y := by
      rw [← conjugationHomeomorph_symm, show (t : A) = conjugationHomeomorph g y from rfl,
        (conjugationHomeomorph g).symm_apply_apply]
    obtain ⟨s,hs,a,ha,z,hz,hT⟩ := hNorm i t g⁻¹ (hy' ▸ hyK) ht
    exact ⟨s,hs,a,mem_iUnion.mpr ⟨i,ha⟩,z,hz,g⁻¹,hy'.symm.trans (congrArg (conjugationHomeomorph g⁻¹) hT)⟩

end Langlands.HarmonicAnalysis.UnitConjugation
