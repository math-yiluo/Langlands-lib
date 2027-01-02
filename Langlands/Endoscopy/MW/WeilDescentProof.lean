import Langlands.Endoscopy.MW.WeilDescent
import Langlands.Weil.Local.SepClosedTopology
import Langlands.Weil.ProfiniteIntegerLiftingProof
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.FiniteSection

/-! # Extension of finite locally constant actions from the local Weil group -/

noncomputable section
open Topology
open Langlands.Weil Langlands.Weil.Archimedean Langlands.Weil.Local.SepClosed
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

namespace Langlands.Endoscopy.MW

namespace WeilDescent

/-- Extend the powers of a Frobenius lift in the Galois group and in the
finite target simultaneously, using the given action on inertia. -/
private theorem extend_action {Γ B : Type} [Group Γ] [TopologicalSpace Γ]
    [NonarchimedeanGroup Γ] [CompactSpace Γ] [T2Space Γ]
    [Group B] [TopologicalSpace B] [NonarchimedeanGroup B] [CompactSpace B] [T2Space B]
    (φ : Γ →ₜ* ProfiniteIntegers) (hd : DenseRange (projection φ))
    (w : Pullback φ) (hw : degree φ w = Multiplicative.ofAdd (1 : ℤ))
    (r : Pullback φ →* B) (hr : Continuous r) :
    ∃ u : Γ →ₜ* B, ∀ x, u (projection φ x) = r x := by
  let j := zpowersHom (Pullback φ) w
  have hj (m : Degree) : degree φ (j m) = m := by
    change degree φ (w ^ m.toAdd) = m
    rw [map_zpow, hw]
    apply Multiplicative.ext
    change m.toAdd • (1 : ℤ) = m.toAdd
    simp
  obtain ⟨s, hs, -⟩ := profiniteIntegerLifting Γ ((projection φ).toMonoidHom.comp j)
  obtain ⟨t, ht, -⟩ := profiniteIntegerLifting B (r.comp j)
  have hs' (m) : s (frobenius m) = projection φ (j m) := DFunLike.congr_fun hs m
  have ht' (m) : t (frobenius m) = r (j m) := DFunLike.congr_fun ht m
  have hsec : (fun z => φ (s z)) = id := by
    have hf : DenseRange frobenius :=
      ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of Degree)
    apply hf.equalizer (φ.continuous.comp s.continuous) continuous_id
    funext m
    change φ (s (frobenius m)) = frobenius m
    rw [hs']
    exact (j m).property.trans (congrArg frobenius (hj m))
  let i : Γ → inertia φ := fun g => ⟨g * (s (φ g))⁻¹, by
    change φ (g * (s (φ g))⁻¹) = 1
    rw [map_mul, map_inv, show φ (s (φ g)) = φ g from congrFun hsec _, mul_inv_cancel]⟩
  have hi : Continuous i :=
    (continuous_id.mul ((s.continuous.comp φ.continuous).inv)).subtype_mk _
  let u (g : Γ) := r (inertiaInclusion φ (i g)) * t (φ g)
  have hu : Continuous u :=
    (hr.comp ((inertiaInclusion φ).continuous.comp hi)).mul (t.continuous.comp φ.continuous)
  have he (x) : u (projection φ x) = r x := by
    have hx : φ (projection φ x) = frobenius (degree φ x) := x.property
    unfold u
    rw [hx, ht', ← map_mul]
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · change projection φ x * (s (φ (projection φ x)))⁻¹ *
        projection φ (j (degree φ x)) = projection φ x
      rw [hx, hs', inv_mul_cancel_right]
    · change 1 * degree φ (j (degree φ x)) = degree φ x
      rw [one_mul, hj]
  have hm : (fun x : Γ × Γ => u (x.1 * x.2)) = (fun x => u x.1 * u x.2) := by
    apply (hd.prodMap hd).equalizer (hu.comp (continuous_fst.mul continuous_snd))
      ((hu.comp continuous_fst).mul (hu.comp continuous_snd))
    funext x
    change u (projection φ x.1 * projection φ x.2) = u (projection φ x.1) * u (projection φ x.2)
    rw [← map_mul, he, he, he, map_mul]
  exact ⟨{ toFun := u, map_one' := by simpa only [map_one] using he 1
           map_mul' := fun a b => congrFun hm (a, b), continuous_toFun := hu }, he⟩

private theorem nonarch (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] :
    FiniteWeilDescent (localProjection F (AlgebraicClosure F)) := by
  intro A _ f hf ho
  let : TopologicalSpace f.range := ⊥
  let : DiscreteTopology f.range := ⟨rfl⟩
  let : NonarchimedeanGroup f.range :=
    ⟨fun U hU => ⟨⟨⊥, isOpen_discrete _⟩, by
      intro a ha
      have ha' : a = 1 := Subgroup.mem_bot.mp ha
      exact ha'.symm ▸ mem_of_mem_nhds hU⟩⟩
  have hc : Continuous f.rangeRestrict := by
    apply continuous_of_tendsto_nhds_one
    intro U hU
    change f.rangeRestrict ⁻¹' U ∈ 𝓝 1
    refine Filter.mem_of_superset (ho.mem_nhds (show f 1 = 1 by rw [map_one])) ?_
    intro x hx
    change f.rangeRestrict x ∈ U
    rw [show f.rangeRestrict x = 1 from Subtype.ext hx]
    exact mem_of_mem_nhds hU
  let E := AlgebraicClosure F
  let : NonarchimedeanGroup Gal(E/F) := absoluteGalois_nonarchimedean F E
  let : CompactSpace Gal(E/F) := absoluteGalois_compactSpace F E
  let : T2Space Gal(E/F) := absoluteGalois_t2Space F E
  obtain ⟨u, hu⟩ := extend_action (localResidueDegree F E) (localProjection_denseRange F E)
    (localGeometricFrobenius F E) (localGeometricFrobenius_degree F E) f.rangeRestrict hc
  obtain ⟨K, t, ht⟩ := exists_finiteStage u.toMonoidHom
    ((isOpen_discrete ({1} : Set f.range) |>.preimage u.continuous).mem_nhds (map_one u))
  exact ⟨K, f.range.subtype.comp t, fun x =>
    congrArg Subtype.val ((ht (localProjection F E x)).trans (hu x))⟩

/-- Divisibility of the complex units kills their image in a finite group. -/
private theorem complex_trivial {A : Type} [Group A] [Finite A]
    (r : ComplexWeil →* A) (z : ComplexWeil) : r z = 1 := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq z.val (Nat.card_pos (α := A))
  have hn : y ≠ 0 := by
    intro h
    apply z.ne_zero
    rw [← hy, h, zero_pow (Nat.card_pos (α := A)).ne']
  have he : (Units.mk0 y hn : ComplexWeil) ^ Nat.card A = z := Units.ext hy
  rw [← he, map_pow, pow_card_eq_one']

private theorem real : FiniteWeilDescent realWeilProjection := by
  intro A _ f hf _
  let : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩
  let e := (IsAlgClosure.equiv ℝ ℂ (AlgebraicClosure ℝ)).autCongr
  let q := realWeilProjection.toMonoidHom
  have hq : Function.Surjective q := e.surjective.comp RealWeil.toGalois_surjective
  have hk : q.ker ≤ f.ker := by
    intro w hw
    have h : w ∈ RealWeil.toGalois.toMonoidHom.ker := by
      apply e.injective
      exact (show e (RealWeil.toGalois w) = 1 from hw).trans (map_one e).symm
    rw [RealWeil.ker_toGalois] at h
    obtain ⟨z, rfl⟩ := h
    exact congrArg Subtype.val (complex_trivial (f.rangeRestrict.comp RealWeil.ofComplex.toMonoidHom) z)
  let u := q.liftOfSurjective hq ⟨f, hk⟩
  have hu (w) : u (q w) = f w :=
    q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hq) ⟨f, hk⟩ w
  have : Finite Gal(AlgebraicClosure ℝ/ℝ) := Finite.of_surjective e e.surjective
  have : T2Space Gal(AlgebraicClosure ℝ/ℝ) := absoluteGalois_t2Space ℝ _
  have ho : IsOpen (u.ker : Set Gal(AlgebraicClosure ℝ/ℝ)) :=
    isClosed_compl_iff.mp (Set.toFinite _).isClosed
  obtain ⟨K, t, ht⟩ := exists_finiteStage u (ho.mem_nhds u.ker.one_mem)
  exact ⟨K, t, fun w => (ht (q w)).trans (hu w)⟩

end WeilDescent

/-- Finite descent for the three local Weil projections. -/
theorem weilDescent : WeilDescentStatement := by
  refine ⟨WeilDescent.nonarch, WeilDescent.real, ?_⟩
  intro A _ f hf _
  refine ⟨⊥, 1, fun z => ?_⟩
  exact (congrArg Subtype.val (WeilDescent.complex_trivial f.rangeRestrict z)).symm

end Langlands.Endoscopy.MW
