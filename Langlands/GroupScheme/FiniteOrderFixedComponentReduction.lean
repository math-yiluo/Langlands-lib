import Langlands.GroupScheme.FiniteOrderFixedComponentStatement
import Langlands.GroupScheme.JordanComponentsStatement
import Langlands.GroupScheme.FiniteOrderStableTorusStatement
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Reduction of the component-group statement to Jordan components and stable tori -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace FiniteOrderFixedComponent

/-- In a group, an element whose `ℓ`-th and `m`-th powers lie in a subgroup lies in it when `ℓ`
and `m` are coprime. -/
theorem mem_of_pow_mem_of_pow_mem {Γ : Type*} [Group Γ] (H : Subgroup Γ) {x : Γ} {ℓ m : ℕ}
    (hℓm : ℓ.Coprime m) (hℓ : x ^ ℓ ∈ H) (hm : x ^ m ∈ H) : x ∈ H := by
  have h := Nat.gcd_eq_gcd_ab ℓ m
  rw [hℓm.gcd_eq_one, Nat.cast_one] at h
  have hx : x = (x ^ ℓ) ^ (ℓ.gcdA m) * (x ^ m) ^ (ℓ.gcdB m) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← h, zpow_one]
  rw [hx]
  exact H.mul_mem (H.zpow_mem hℓ _) (H.zpow_mem hm _)

/-- Postcomposition of rational points is functorial. -/
theorem rationalPoints_map_comp_apply {k : Type u} [CommRing k]
    {G H L : GroupScheme (Spec (CommRingCat.of k))} (f : G ⟶ H) (g : H ⟶ L)
    (x : rationalPoints G) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp [rationalPoints.map_apply]

/-- A point fixed by an automorphism is fixed by all its powers. -/
theorem comp_pow_asIso_hom {S : Scheme.{u}} {G : GroupScheme S} (α : Aut G) {T : Over S}
    (x : T ⟶ G.X) (hx : x ≫ α.asIso.hom.hom.hom = x) (n : ℕ) :
    x ≫ (α ^ n).asIso.hom.hom.hom = x := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ', ← Category.assoc, ih, hx]

/-- The fixed subgroup of an endomorphism commutes with base change. -/
theorem endomorphismFixedSubgroup_baseChange {S S' : Scheme.{u}} (b : S' ⟶ S) {G : GroupScheme S}
    (f : G ⟶ G) :
    (endomorphismFixedSubgroup f).baseChange b =
      endomorphismFixedSubgroup ((GroupScheme.baseChange b).map f) := by
  ext T x
  rw [SubgroupFunctor.mem_baseChange, mem_endomorphismFixedSubgroup,
    mem_endomorphismFixedSubgroup, ← baseChangePointsEquiv_comp]
  exact (baseChangePointsEquiv b G T).injective.eq_iff

/-- **The norm map on a stable torus.** Let `α` be an automorphism of `G` with `α ^ m = 1`, `j`
a representative of its fixed subgroup, `i : A ⟶ G` a monomorphism from a connected commutative
group scheme with `β ≫ i = i ≫ α`, and `a` a point of `A` whose image is fixed by `α`. Then the
`m`-th power of the image of `a` comes from the identity component of the fixed-point group. -/
theorem exists_identityComponent_pow_of_stable {K : Type u} [Field K]
    {G C : GroupScheme (Spec (CommRingCat.of K))} [Smooth C.X.hom] [IsAffineHom C.X.hom]
    (α : Aut G) {m : ℕ} (hαm : α ^ m = 1) (j : C ⟶ G)
    (hj : (endomorphismFixedSubgroup α.asIso.hom).IsRepresentedBy j)
    {A : CommGroupScheme (Spec (CommRingCat.of K))} [ConnectedSpace A.X.left]
    (i : A.toGrp ⟶ G) (β : A ⟶ A) [Mono i.hom.hom]
    (hβ : CommGroupScheme.groupHom β ≫ i = i ≫ α.asIso.hom) (a : rationalPoints A.toGrp)
    (ha : rationalPoints.map i a ≫ α.asIso.hom.hom.hom = rationalPoints.map i a) :
    ∃ y : rationalPoints (identityComponent C),
      rationalPoints.map (identityComponentι C ≫ j) y = rationalPoints.map i a ^ m := by
  classical
  set p : ℕ → (A ⟶ A) := fun n => (fun f => f ≫ β)^[n] (𝟙 A) with hp
  have hp0 : p 0 = 𝟙 A := rfl
  have hpsucc : ∀ n, p (n + 1) = p n ≫ β := fun n =>
    Function.iterate_succ_apply' (fun f => f ≫ β) n (𝟙 A)
  have hpi : ∀ n, CommGroupScheme.groupHom (p n) ≫ i = i ≫ (α ^ n).asIso.hom := by
    intro n
    induction n with
    | zero =>
      rw [hp0, pow_zero]
      exact (Category.id_comp i).trans (Category.comp_id i).symm
    | succ n ih =>
      rw [hpsucc, pow_succ', Aut.mul_asIso, Iso.trans_hom]
      change CommGroupScheme.groupHom (p n) ≫ CommGroupScheme.groupHom β ≫ i = _
      rw [hβ, ← Category.assoc, ih, Category.assoc]
  have hpm : p m = 𝟙 A := by
    have h := hpi m
    rw [hαm] at h
    have h' : CommGroupScheme.groupHom (p m) = 𝟙 A.toGrp := by
      apply Grp.hom_ext
      apply (cancel_mono i.hom.hom).mp
      simpa using congrArg (fun x => x.hom.hom) h
    exact h'
  set N : A ⟶ A := ∑ k ∈ Finset.range m, p k with hN
  have hNβ : N ≫ β = N := by
    have h1 : N ≫ β = ∑ k ∈ Finset.range m, p (k + 1) := by
      rw [hN, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun k _ => (hpsucc k).symm
    have h2 := (Finset.sum_range_succ' p m).symm.trans (Finset.sum_range_succ p m)
    rw [hpm, hp0] at h2
    rw [h1, hN]
    exact add_right_cancel h2
  have hφ : (CommGroupScheme.groupHom N ≫ i) ≫ α.asIso.hom = CommGroupScheme.groupHom N ≫ i := by
    rw [Category.assoc, ← hβ, ← Category.assoc]
    change CommGroupScheme.groupHom (N ≫ β) ≫ i = _
    rw [hNβ]
  let ψ : A.toGrp ⟶ C := hj.liftOfLE (CommGroupScheme.groupHom N ≫ i)
    ((range_le_endomorphismFixedSubgroup_iff _ _).2 hφ)
  have hψ : ψ ≫ j = CommGroupScheme.groupHom N ≫ i := hj.liftOfLE_comp _ _
  have e : IdentityComponent.factor C ψ ≫ identityComponentι C ≫ j =
      CommGroupScheme.groupHom N ≫ i := by
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι, hψ]
  have hpa : ∀ k, rationalPoints.map (CommGroupScheme.groupHom (p k)) a = a := by
    intro k
    apply (cancel_mono i.hom.hom).mp
    have h := congrArg (fun f => a ≫ f.hom.hom) (hpi k)
    simp only [Grp.comp_hom_hom] at h
    rw [rationalPoints.map_apply, Category.assoc, h, ← Category.assoc]
    exact comp_pow_asIso_hom α _ ha k
  have hNa : rationalPoints.map (CommGroupScheme.groupHom N) a = a ^ m := by
    have h := map_sum (GroupScheme.evalHom A.toGrp A.toGrp (Over.mk (𝟙 _)) a) p
      (Finset.range m)
    have h' := congrArg Additive.toMul h
    rw [toMul_sum] at h'
    change rationalPoints.map (CommGroupScheme.groupHom N) a =
      ∏ k ∈ Finset.range m, rationalPoints.map (CommGroupScheme.groupHom (p k)) a at h'
    rw [h']
    simp [hpa]
  refine ⟨rationalPoints.map (IdentityComponent.factor C ψ) a, ?_⟩
  rw [← rationalPoints_map_comp_apply, e, rationalPoints_map_comp_apply, hNa, map_pow]

/-- **The geometric case.** Over an algebraically closed field of characteristic zero, the two
inputs give: the `m`-th power of every rational point of the fixed-point group lies in its
identity component. -/
theorem pow_mem_identityComponent_of_isAlgClosed (hJ : JordanComponentsStatement.{u})
    (hS : FiniteOrderStableTorusStatement.{u}) {K : Type u} [Field K] [IsAlgClosed K]
    [CharZero K] {G C : GroupScheme (Spec (CommRingCat.of K))} (hG : IsConnectedReductive G)
    (α : Aut G) {m : ℕ} (hm : 0 < m) (hαm : α ^ m = 1) (j : C ⟶ G)
    (hj : (endomorphismFixedSubgroup α.asIso.hom).IsRepresentedBy j)
    (hclosed : IsClosedSubgroup j) [Smooth C.X.hom] [IsAffineHom C.X.hom]
    (c : rationalPoints C) :
    c ^ m ∈ (rationalPoints.map (identityComponentι C)).range := by
  obtain ⟨s, u, hsu, hcomm, hsT, hH⟩ := hJ K G hG (rationalPoints.map j c)
  obtain ⟨⟨s', hs'⟩, ⟨u', hu'⟩⟩ := hH C j hclosed ‹_› ⟨c, rfl⟩
  have hsfix : s ≫ α.asIso.hom.hom.hom = s := by
    have hmem : s ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 _)) :=
      SubgroupFunctor.mem_range.2 ⟨s', hs'⟩
    rw [hj.2] at hmem
    exact hmem
  obtain ⟨A, i, β, hA, hiC, hβ, a, ha⟩ := hS K G hG α m hm hαm s hsfix hsT
  have : ConnectedSpace A.X.left := hA.connectedSpace
  have : Mono i.hom.hom := IsClosedSubgroup.mono_overHom hiC
  have : Mono j.hom.hom := hj.1
  have hafix : rationalPoints.map i a ≫ α.asIso.hom.hom.hom = rationalPoints.map i a := by
    rw [ha]
    exact hsfix
  obtain ⟨y, hy⟩ := exists_identityComponent_pow_of_stable α hαm j hj i β hβ a hafix
  refine ⟨y * u' ^ m, ?_⟩
  have hjinj : Function.Injective (rationalPoints.map j) := fun x z h =>
    (cancel_mono j.hom.hom).mp h
  apply hjinj
  rw [← rationalPoints_map_comp_apply, map_mul, map_pow, hy, hu', ha, map_pow, ← hsu,
    (Commute.mul_pow hcomm m)]

/-- **Descent from the algebraic closure.** Over a field of characteristic zero, the `m`-th power
of every rational point of the fixed-point group lies in its identity component. -/
theorem pow_mem_identityComponent (hJ : JordanComponentsStatement.{u})
    (hS : FiniteOrderStableTorusStatement.{u}) {k : Type u} [Field k] [CharZero k]
    {G C : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    (α : Aut G) {m : ℕ} (hm : 0 < m) (hαm : α ^ m = 1) (j : C ⟶ G)
    (hj : (endomorphismFixedSubgroup α.asIso.hom).IsRepresentedBy j)
    (hclosed : IsClosedSubgroup j) [Smooth C.X.hom] [IsAffineHom C.X.hom]
    (c : rationalPoints C) :
    c ^ m ∈ (rationalPoints.map (identityComponentι C)).range := by
  let b : Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ Spec (CommRingCat.of k) :=
    toAlgebraicClosure k
  let F := GroupScheme.baseChange b
  have hGK : IsConnectedReductive (F.obj G) := hG.baseChange_toAlgebraicClosure
  let αK : Aut (F.obj G) := F.mapAut G α
  have hαK : αK ^ m = 1 := by
    rw [← map_pow, hαm, map_one]
  have hjK : (endomorphismFixedSubgroup αK.asIso.hom).IsRepresentedBy (F.map j) := by
    have h := hj.baseChange b
    rw [endomorphismFixedSubgroup_baseChange] at h
    exact h
  have hclosedK : IsClosedSubgroup (F.map j) := hclosed.baseChange b
  have : Smooth (F.obj C).X.hom :=
    IdentityComponent.smooth_baseChange C (algebraMap k (AlgebraicClosure k))
  have : IsAffineHom (F.obj C).X.hom :=
    IdentityComponent.isAffineHom_baseChange C (algebraMap k (AlgebraicClosure k))
  let T : Over (Spec (CommRingCat.of (AlgebraicClosure k))) := Over.mk (𝟙 _)
  let pt : (Over.map b).obj T ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k))) :=
    Over.homMk b (by simp [T])
  let c' : rationalPoints (F.obj C) := (baseChangePointsEquiv b C T).symm (pt ≫ c)
  obtain ⟨y, hy⟩ := pow_mem_identityComponent_of_isAlgClosed hJ hS hGK αK hm hαK (F.map j) hjK
    hclosedK c'
  let z := baseChangePointsEquiv b (identityComponent C) T
    (y ≫ (IdentityComponent.baseChangeIso C (algebraMap k (AlgebraicClosure k))).inv.hom.hom)
  have key : pt ≫ c ^ m = z ≫ (identityComponentι C).hom.hom := by
    calc pt ≫ c ^ m = (pt ≫ c) ^ m := MonObj.comp_pow c m pt
      _ = baseChangePointsEquiv b C T (c' ^ m) := by
        rw [map_pow]
        simp only [c', MulEquiv.apply_symm_apply]
      _ = baseChangePointsEquiv b C T (y ≫ (identityComponentι (F.obj C)).hom.hom) := by
        rw [← hy]
        rfl
      _ = baseChangePointsEquiv b C T
          ((y ≫ (IdentityComponent.baseChangeIso C
            (algebraMap k (AlgebraicClosure k))).inv.hom.hom) ≫
            (F.map (identityComponentι C)).hom.hom) := by
        rw [Category.assoc, ← Grp.comp_hom_hom, IdentityComponent.baseChangeIso_inv_comp]
      _ = z ≫ (identityComponentι C).hom.hom :=
        baseChangePointsEquiv_comp b (identityComponentι C) T _
  have hrange : Set.range (c ^ m).left ⊆ Set.range (identityComponentι C).hom.hom.left := by
    rintro _ ⟨x, rfl⟩
    let y0 : Spec (CommRingCat.of (AlgebraicClosure k)) :=
      IsLocalRing.closedPoint (AlgebraicClosure k)
    have hx : x = b y0 := @Subsingleton.elim (Spec (CommRingCat.of k)) _ x _
    have h := congrArg (fun g : (Over.map b).obj T ⟶ C.X => g.left y0) key
    simp only [Over.comp_left, Scheme.Hom.comp_apply] at h
    refine ⟨z.left y0, ?_⟩
    rw [hx]
    exact h.symm
  exact ⟨FiniteEtaleImage.liftOver (identityComponentι C).hom.hom (c ^ m) hrange,
    FiniteEtaleImage.liftOver_fac _ _ _⟩

end FiniteOrderFixedComponent

open FiniteOrderFixedComponent in
/-- **Reduction.** `JordanComponentsStatement` and `FiniteOrderStableTorusStatement` imply
`FiniteOrderFixedComponentStatement`. -/
theorem finiteOrderFixedComponent_of_jordanComponents_of_stableTorus
    (hJ : JordanComponentsStatement.{u}) (hS : FiniteOrderStableTorusStatement.{u}) :
    FiniteOrderFixedComponentStatement.{u} := by
  intro k _ _ G hG α m hαm C j hj hclosed hC ℓ hℓ hℓm c hc
  have : Smooth C.X.hom := hC
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsClosedImmersion j.hom.hom.left := hclosed
  have : IsAffineHom C.X.hom := by
    have h : IsAffineHom (j.hom.hom.left ≫ G.X.hom) := inferInstance
    simpa only [Over.w] using h
  have hm : 0 < m := by
    refine Nat.pos_of_ne_zero fun h => ?_
    subst h
    exact hℓ.one_lt.ne' (Nat.coprime_zero_right ℓ |>.mp hℓm)
  exact mem_of_pow_mem_of_pow_mem _ hℓm hc
    (pow_mem_identityComponent hJ hS hG α hm hαm j hj hclosed c)

end Langlands.GroupScheme
