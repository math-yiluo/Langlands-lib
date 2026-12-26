import Langlands.Endoscopy.Cover.RealComponents
import Langlands.Endoscopy.Cover.RealKernelProof
import Mathlib.GroupTheory.FiniteAbelian.Duality

/-! # Recovering the component group from finite characters -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open ProfiniteGrp _root_.CategoryTheory

universe u

namespace CompletesPeriods

private theorem separate {G : Type*} [CommGroup G] [Finite G] {x : G} (hx : x ≠ 1) :
    ∃ χ : G →* rootsOfUnity (Monoid.exponent G) ℂ, χ x ≠ 1 := by
  obtain ⟨χ,hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
  have hh (g) : χ g ∈ rootsOfUnity (Monoid.exponent G) ℂ := by
    rw [mem_rootsOfUnity,← map_pow,Monoid.pow_exponent_eq_one,map_one]
  exact ⟨χ.codRestrict _ hh,fun h => hχ (congrArg Subtype.val h)⟩

variable {A K : Type u} [CommGroup A] [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]

private abbrev component (K : Type u) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] :=
  K ⧸ Subgroup.connectedComponentOfOne K

private theorem descends {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (χ : K →ₜ* G) : ∃ ψ : component K →ₜ* G, ∀ k, ψ (QuotientGroup.mk k) = χ k := by
  let N := Subgroup.connectedComponentOfOne K
  have hn : N ≤ χ.toMonoidHom.ker := by
    intro k hk
    exact ((isClopen_discrete {(1 : G)}).preimage χ.continuous).connectedComponent_subset
      (x := (1 : K)) (map_one χ) hk
  let ψ := QuotientGroup.lift N χ.toMonoidHom hn
  have hc : Continuous ψ := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr χ.continuous
  exact ⟨⟨ψ,hc⟩,fun _ => rfl⟩

private theorem component_totallyDisconnected (K : Type u) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] : TotallyDisconnectedSpace (component K) := by
  apply totallyDisconnectedSpace_iff_connectedComponent_one.mpr
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_connectedComponent,?_⟩
  intro y hy
  obtain ⟨k,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.connectedComponentOfOne K) y
  apply (QuotientGroup.eq_one_iff _).mpr
  change k ∈ connectedComponent (1 : K)
  rw [connectedComponent_eq_iInter_isClopen,Set.mem_iInter]
  intro s
  obtain ⟨H,hH⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    s.property.1 s.property.2
  apply hH
  have : DiscreteTopology (K ⧸ H.toSubgroup) := QuotientGroup.discreteTopology H.isOpen
  let χ : K →ₜ* K ⧸ H.toSubgroup := ⟨QuotientGroup.mk' _,QuotientGroup.continuous_mk⟩
  obtain ⟨ψ,hψ⟩ := descends χ
  have hm : ψ (QuotientGroup.mk k) = 1 :=
    ((isClopen_discrete {(1 : K ⧸ H.toSubgroup)}).preimage ψ.continuous).connectedComponent_subset
      (x := (1 : component K)) (map_one ψ) hy
  rw [hψ] at hm
  exact (QuotientGroup.eq_one_iff _).mp hm

private abbrev Completion (A : Type u) [CommGroup A] :=
  ProfiniteCompletion.completion (GrpCat.of A)

variable (f : A →* K)
  (h : ∀ n : ℕ, [NeZero n] → Function.Bijective
    (fun χ : K →ₜ* rootsOfUnity n ℂ => χ.toMonoidHom.comp f))
  (b : Completion A →ₜ* component K)
  (hb : ∀ a, b (ProfiniteCompletion.etaFn (GrpCat.of A) a) = periodComponents f a)

include h hb in
private theorem injective : Function.Injective b := by
  apply (injective_iff_map_eq_one b).mpr
  intro x hx
  apply Subtype.ext
  funext N
  let Q := (ProfiniteCompletion.diagram (GrpCat.of A)).obj N
  let π : Completion A →ₜ* Q := ((limitCone (ProfiniteCompletion.diagram (GrpCat.of A))).π.app N).hom
  change π x = 1
  by_contra hn
  let S := A ⧸ N.toSubgroup
  have : Finite S := inferInstanceAs (Finite (A ⧸ N.toSubgroup))
  let y : S := π x
  obtain ⟨χ,hχ⟩ := separate (show y ≠ 1 from hn)
  obtain ⟨φ,hφ⟩ := (h (Monoid.exponent S)).2 (χ.comp (QuotientGroup.mk' N.toSubgroup))
  obtain ⟨ψ,hψ⟩ := descends φ
  let c : Q → rootsOfUnity (Monoid.exponent S) ℂ := χ
  have : Finite Q := ‹Finite S›
  have hc : Continuous c := continuous_of_discreteTopology
  have he : ψ ∘ b = c ∘ π := by
    apply (ProfiniteCompletion.denseRange (G := GrpCat.of A)).equalizer
      (ψ.continuous.comp b.continuous) (hc.comp π.continuous)
    funext a
    change ψ (b (ProfiniteCompletion.etaFn (GrpCat.of A) a)) = _
    rw [hb]
    exact (hψ (f a)).trans (DFunLike.congr_fun hφ a)
  apply hχ
  change c (π x) = 1
  rw [← Function.comp_apply (f := c),← he,Function.comp_apply,hx,map_one]

include h hb in
private theorem surjective [CompactSpace K] [T2Space (component K)]
    [TotallyDisconnectedSpace (component K)] : Function.Surjective b := by
  let H : ClosedSubgroup (component K) := ⟨b.toMonoidHom.range,(isCompact_range b.continuous).isClosed⟩
  intro y
  change y ∈ H.toSubgroup
  rw [closedSubgroup_eq_sInf_open H,Subgroup.mem_sInf]
  rintro N ⟨hN,hle⟩
  have : DiscreteTopology (component K ⧸ N) := QuotientGroup.discreteTopology hN
  have : Finite (component K ⧸ N) := finite_of_compact_of_discrete
  by_contra hy
  let π := QuotientGroup.mk' N
  obtain ⟨χ,hχ⟩ := separate (show π y ≠ 1 from fun h => hy ((QuotientGroup.eq_one_iff _).mp h))
  let q := QuotientGroup.mk' (Subgroup.connectedComponentOfOne K)
  let φ : K →ₜ* rootsOfUnity (Monoid.exponent (component K ⧸ N)) ℂ :=
    ⟨(χ.comp π).comp q, (continuous_of_discreteTopology (f := χ)).comp
      (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk)⟩
  have hφ : φ = 1 := by
    apply (h _).1
    apply MonoidHom.ext
    intro a
    change χ (π (periodComponents f a)) = 1
    rw [← hb]
    have he : π (b (ProfiniteCompletion.etaFn (GrpCat.of A) a)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hle ⟨_,rfl⟩)
    rw [he,map_one]
  obtain ⟨k,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.connectedComponentOfOne K) y
  exact hχ (DFunLike.congr_fun hφ k)

include h in
/-- A bijection on every group of finite characters recognizes the profinite
    completion after projection to the component group. -/
theorem of_finiteCharacters [CompactSpace K] [T2Space K] : CompletesPeriods f := by
  have : IsClosed (Subgroup.connectedComponentOfOne K : Set K) := isClosed_connectedComponent
  have : TotallyDisconnectedSpace (component K) := component_totallyDisconnected K
  let j : Completion A →ₜ* component K :=
    (ProfiniteCompletion.lift (P := ProfiniteGrp.of (component K)) (GrpCat.ofHom (periodComponents f))).hom
  have hj (a) : j (ProfiniteCompletion.etaFn (GrpCat.of A) a) = periodComponents f a :=
    ConcreteCategory.congr_hom (ProfiniteCompletion.lift_eta (P := ProfiniteGrp.of (component K))
      (GrpCat.ofHom (periodComponents f))) a
  let e := MulEquiv.ofBijective j ⟨injective f h j hj,surjective f h j hj⟩
  let t := e.toEquiv.toHomeomorphOfContinuousClosed j.continuous j.continuous.isClosedMap
  refine ⟨{ e with continuous_toFun := j.continuous, continuous_invFun := t.symm.continuous }, hj, ?_⟩
  intro y hy
  apply ContinuousMulEquiv.ext
  have he : ⇑y = ⇑j := (ProfiniteCompletion.denseRange (G := GrpCat.of A)).equalizer
    y.continuous j.continuous (funext fun a => (hy a).trans (hj a).symm)
  exact congrFun he

private theorem residual [Group.FG A] : Group.ResiduallyFinite A := by
  classical
  obtain ⟨ι,J,hι,hJ,p,hp,e,⟨i⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod A
  have (a : ι) : NeZero (p a ^ e a) := ⟨pow_ne_zero _ (hp a).ne_zero⟩
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{u,0}
  intro x hx
  by_cases h₁ : (i x).1 = 1
  · let Y := (a : ι) → Multiplicative (ZMod (p a ^ e a))
    refine ⟨Y,inferInstance,inferInstance,(MonoidHom.snd _ _).comp i.toMonoidHom,?_⟩
    intro h₂
    exact hx (i.injective ((Prod.ext h₁ h₂).trans (map_one i).symm))
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h₁
  let r := (Pi.evalMonoidHom (fun _ : J => Multiplicative ℤ) a).comp
    ((MonoidHom.fst _ _).comp i.toMonoidHom)
  let z := (r x).toAdd
  have hz : z ≠ 0 := ha
  let n := z.natAbs + 1
  have : NeZero n := ⟨Nat.succ_ne_zero _⟩
  refine ⟨Multiplicative (ZMod n), inferInstance, inferInstance,
    (Int.castAddHom (ZMod n)).toMultiplicative.comp r,?_⟩
  intro he
  change (z : ZMod n) = 0 at he
  have hd : n ∣ z.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he)
  exact Nat.not_succ_le_self _ (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd)

/-- Finite generation ensures that periods remain distinct in the quotient. -/
theorem injective_of_fg [Group.FG A] (hf : CompletesPeriods f) : Function.Injective (periodComponents f) := by
  obtain ⟨e,he,_⟩ := hf
  intro x y hxy
  rw [← he,← he] at hxy
  exact (ProfiniteCompletion.etaFn_injective_iff_residuallyFinite (GrpCat.of A)).mpr
    (residual (A := A)) (e.injective hxy)

end CompletesPeriods

/-- The period map to the component group is profinite completion. -/
theorem realComponents : RealComponentsStatement.{u} := by
  intro Γ M _ _ _ _ c ρ
  have h := CompletesPeriods.of_finiteCharacters (realEmbedding c ρ)
    (fun n _ => ((realKernel c ρ).2.2.2 n).1)
  refine ⟨h,?_⟩
  intro hM
  have ht : Module.Finite ℤ (Representation.Coinvariants ρ) :=
    Representation.Coinvariants.instFinite ρ
  have : Group.FG (RealKernel ρ) := AddGroup.fg_iff_mul_fg.mp
    (Module.Finite.iff_addGroup_fg.mp ht)
  exact CompletesPeriods.injective_of_fg _ h

end Langlands.Endoscopy.Cover
