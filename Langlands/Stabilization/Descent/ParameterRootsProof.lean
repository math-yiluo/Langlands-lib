import Langlands.Stabilization.Descent.ParameterRoots
import Langlands.Stabilization.TwistedElliptic.MWLocal
import Langlands.Stabilization.TwistedElliptic.SignedSupportProof
import Langlands.Stabilization.TwistedElliptic.CentralRootKernel
import Langlands.Stabilization.TwistedElliptic.EndoscopicSpaceReduction
import Langlands.Stabilization.TwistedElliptic.DerivedCoverLiftProof

/-! # Signed Weyl generation at geometric torus parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic GaloisH1 GeometricRoot EndoscopicTorus
open MW.Neutral MW.Local

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace ParameterRoots

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {T : EndoscopicTorus L} {q : Geom L.group}

local notation "K" => AlgebraicClosure F
local notation "B" => Spec (CommRingCat.of K)

omit [NumberField F] in
/-- The norm itself, before the possible doubling in the endoscopic pair,
is trivial on points with central image. -/
private theorem norm_central (a : T.OrbitRoot) (z : T.Points)
    (hz : T.incl z ∈ Subgroup.center (Geom L.group)) :
    value a.normRoot (T.conorm z) = 1 := by
  have hc : IsCentralPoint (T.incl z) := by
    apply InnerFormCochain.isCentralPoint_of_commute L.quasiSplit.isConnectedReductive
    intro g
    exact (Subgroup.mem_center_iff.mp hz g).symm
  have hroot (n : ℕ) : GeometricRoot.value
      ((fun ψ : Ch T.R.T => geomTorusMap T.twistT.inv ≫ ψ)^[n] a.α) z = 1 := by
    rw [GeometricRoot.value_iterate]
    have hv := (centralRootKernel L.quasiSplit.isConnectedReductive T.R.t T.admissible.1
      ((⇑(onPoints T.twistT.inv))^[n] z)).mp (EndoscopicSpaceReduction.iterate_central T hc n)
    have hα := hv (a.α, a.dual ≫ geomTorusMap T.R.r) a.actual
    exact hα
  have hn : geomTorusMap T.norm ≫ a.normRoot = a.toRoot.rootSum := a.norms.1
  change GeometricRoot.value a.normRoot (onPoints T.norm z) = 1
  rw [← GeometricRoot.value_comp, hn, EndoscopicTorus.Root.rootSum, GeometricRoot.value_sum_range]
  exact Finset.prod_eq_one fun n _ => hroot n

omit [NumberField F] in
/-- On the torus the twisted centralizer equation reduces to fixedness. -/
private theorem torus_fixed_iff (hq : q ∈ T.incl.range) {S : CommGroupScheme B}
    (f : S ⟶ geometric T.R.T) :
    SubgroupFunctor.range (CommGroupScheme.groupHom f ≫ T.geomT) ≤
      SubgroupFunctor.range (C L q).hom ↔ f ≫ geomTorusMap T.twistT.hom = f := by
  let k := CommGroupScheme.groupHom f ≫ T.geomT
  have hle := SubgroupFunctor.range_comp_le (CommGroupScheme.groupHom f) T.geomT
  have he : SubgroupFunctor.range k ≤ SubgroupFunctor.range (C L q).hom ↔
      SubgroupFunctor.range k ≤ endomorphismFixedSubgroup L.twistClosure.hom := by
    rw [(C L q).represents.2]
    exact ⟨fun h U x hx => (T.mem_fixed_iff_of_torus hq (hle U hx)).mpr (h U hx),
      fun h U x hx => (T.mem_fixed_iff_of_torus hq (hle U hx)).mp (h U hx)⟩
  have ht : T.geomT ≫ L.twistClosure.hom =
      CommGroupScheme.groupHom (geomTorusMap T.twistT.hom) ≫ T.geomT := T.geomT_comp_geomTwist
  rw [he, range_le_endomorphismFixedSubgroup_iff]
  unfold k
  rw [Category.assoc, ht, ← Category.assoc]
  have := T.geom_maximal.2.1.mono_overHom
  exact ⟨fun h => Additive.ofMul.injective (grp_cancel_mono T.geomT _ _ h),
    fun h => congrArg (fun u => CommGroupScheme.groupHom u ≫ T.geomT) h⟩

/-- The fixed torus of the derived cover maps into the neutral centralizer. -/
private theorem fixed_le (hq : q ∈ T.incl.range) :
    SubgroupFunctor.range T.fixedInclusion ≤ SubgroupFunctor.range (incl L q) := by
  have hf : T.fixedMap ≫ geomTorusMap T.twistT.hom = T.fixedMap := by
    rw [fixedMap, Category.assoc, ← r_twist_geom, ← Category.assoc,
      ← geomTorusMap_comp, T.j_twist]
  have hl := (torus_fixed_iff hq T.fixedMap).mpr hf
  have hS := Elliptic.DualRealization.isSplitTorus_algebraicClosure T.Usc T.torusUsc
  obtain ⟨f, hf', -⟩ := IdentityComponent.existsUnique_factor_of_isSplitTorus (C L q).group
    hS ((C L q).closed.isRepresentedBy_range.liftOfLE _ hl)
  apply SubgroupFunctor.range_le_of_factor f
  rw [MW.Local.incl, ← Category.assoc, hf', (C L q).closed.isRepresentedBy_range.liftOfLE_comp]

/-- The preserved pair and the endoscopic torus have the same image on
geometric points. This suffices to factor the neutral maximal torus. -/
private theorem neutral_torus (A : MW.Frame L) (hq : q ∈ A.T.incl.range) :
    IsConnectedReductive (identityComponent (C L q).group) ∧
    ∃ (S : CommGroupScheme B) (i : S.toGrp ⟶ identityComponent (C L q).group)
      (e : S ⟶ geometric A.T.R.T) (w : geometric A.T.Usc ⟶ S),
      IsMaximalTorus i ∧ IsSplitTorus S.toGrp ∧
      i ≫ incl L q = CommGroupScheme.groupHom e ≫ A.T.geomT ∧ w ≫ e = A.T.fixedMap := by
  have := L.reductiveClosure.isAffineHom
  obtain ⟨hH, ν, χ, hν, hχ, -⟩ := direction hq
  have := hH.isAffineHom
  have := hH.smooth
  have ht := A.P.pair.2.1
  have := ht.2.1.mono_overHom
  obtain ⟨S, i, f, _, hi, hS, hf, -⟩ :=
    Endoscopy.Weighted.DiagramPinnedNormalizerProof.exists_torus L.reductiveClosure
      A.P.t ht.1.isRelativeTorus.isSplitTorus_of_isAlgClosed ht (incl L q) ν hν χ hχ
  have : Smooth S.toGrp.X.hom := hS.smooth
  have : IsReduced S.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ S.toGrp.X.hom
  have hle : SubgroupFunctor.range (i ≫ incl L q) ≤ SubgroupFunctor.range A.T.geomT := by
    apply SubgroupFunctor.range_le_of_algClosed_points A.T.geom_maximal.2.1
    intro x hx
    apply (WeylPoints.mem_range_carrier_iff A.T.R.t _).mpr
    apply (mem_torus A _).mpr
    rw [← hf] at hx
    exact SubgroupFunctor.range_comp_le _ _ _ hx
  let e := A.T.geom_maximal.2.1.isRepresentedBy_range.liftOfLE _ hle
  have he : i ≫ incl L q = e ≫ A.T.geomT :=
    (A.T.geom_maximal.2.1.isRepresentedBy_range.liftOfLE_comp _ hle).symm
  obtain ⟨w, hw⟩ := lift_torus_intersection hH (incl L q) (closed L q) i hi
    A.T.geomT A.T.geom_maximal.2.1 e he (CommGroupScheme.groupHom A.T.fixedMap) (fixed_le hq)
  exact ⟨hH, S, i, Additive.ofMul e, Additive.ofMul w, hi, hS, he, congrArg Additive.ofMul hw⟩

section Coroots

variable {H : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))} [IsAffineHom H.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))}
  {i : S.toGrp ⟶ H} (j : H ⟶ overClosure L.group) (e : S ⟶ geometric T.R.T)
  (he : i ≫ j = CommGroupScheme.groupHom e ≫ T.geomT)

include he in
/-- The image of a coroot under the subgroup inclusion belongs to the
ambient coroot lattice, by functoriality of the derived covers. -/
private theorem coroot_image (hH : IsConnectedReductive H)
    (hi : IsMaximalTorus i) (hS : IsSplitTorus S.toGrp)
    {J : Type} [Finite J] {P : RootDatum J (characterLattice S) (cocharacterLattice S)}
    (hP : IsRootDatumOf i P) (hred : P.IsReduced) (a : J) :
    (P.coroot a ≫ e) ∈ T.choice.corootImage K := by
  obtain ⟨D, U, d, π, h⟩ := simplyConnectedDerivedCoverExistence K H hH
  let X : AlgebraicFundamentalGroup.Choice K H := ⟨S, i, hi, D, U, d, π, h⟩
  have hs : X.scInclusion ≫ π ≫ d = CommGroupScheme.groupHom X.scToTorus ≫ i :=
    subgroupIntersection_condition (π ≫ d) i
  obtain ⟨ν, hν⟩ := StableCoroot.lift_coroot h X.scInclusion_isMaximalTorus hi hS
    X.scToTorus hs hP hred a
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  have hb : IsSimplyConnectedDerivedCover (b.map T.R.dG) (b.map T.R.πG) :=
    T.R.coverG.fieldBaseChange K
  obtain ⟨u, hu⟩ := derivedCoverLift K H _ D U _ _ d π _ _ h hb j
  apply T.choice.mem_corootImage_of_lift (E := K) (CommGroupScheme.groupHom ν ≫ X.scInclusion ≫ u)
  change (CommGroupScheme.groupHom ν ≫ X.scInclusion ≫ u) ≫ b.map (T.R.πG ≫ T.R.dG) =
    CommGroupScheme.groupHom (P.coroot a ≫ e) ≫ T.geomT
  rw [Functor.map_comp, Category.assoc, Category.assoc, hu, ← Category.assoc π,
    ← Category.assoc X.scInclusion, hs, Category.assoc, he, ← hν]
  change CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom X.scToTorus ≫
    CommGroupScheme.groupHom e ≫ T.geomT =
    ((CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom X.scToTorus) ≫
      CommGroupScheme.groupHom e) ≫ T.geomT
  simp only [Category.assoc]

include he in
/-- Since the torus in the subgroup is fixed by the twist, the lift to the
ambient covering torus is fixed as well. It therefore comes from `T.Usc`. -/
private theorem lift_coroot (hj : IsClosedSubgroup j) (hH : IsConnectedReductive H)
    (hi : IsMaximalTorus i) (hS : IsSplitTorus S.toGrp)
    (hf : e ≫ geomTorusMap T.twistT.hom = e)
    (w : geometric T.Usc ⟶ S) (hw : w ≫ e = T.fixedMap)
    {J : Type} [Finite J] {P : RootDatum J (characterLattice S) (cocharacterLattice S)}
    (hP : IsRootDatumOf i P) (hred : P.IsReduced) (a : J) :
    ∃ v : Adelic.X T.Usc, v ≫ w = P.coroot a := by
  obtain ⟨g⟩ := T.nonempty_geom
  have hm := coroot_image j e he hH hi hS hP hred a
  have hspan : T.choice.corootImage K = g.P.corootSpan ℤ :=
    T.choice.corootImage_eq_corootSpan L.quasiSplit.isConnectedReductive g.isRootDatum
  rw [hspan] at hm
  obtain ⟨z, hz⟩ := (MarkedIndex.mem_span_iff g _).mp hm
  have hz' : z ≫ geomTorusMap T.twistSc.hom = z := by
    apply T.r_injective
    change (z ≫ geomTorusMap T.twistSc.hom) ≫ geomTorusMap T.R.r = z ≫ geomTorusMap T.R.r
    rw [Category.assoc, r_twist_geom, ← Category.assoc, hz, Category.assoc, hf]
  obtain ⟨v, hv⟩ := T.exists_j_factor z hz'
  have hv' : (v ≫ w) ≫ e = P.coroot a ≫ e := by
    rw [Category.assoc, hw, fixedMap, ← Category.assoc, hv, hz]
  have := hj.mono_overHom
  have := hi.2.1.mono_overHom
  have hcancel (x y : cocharacterLattice S) (h : x ≫ e = y ≫ e) : x = y := by
    suffices CommGroupScheme.groupHom x = CommGroupScheme.groupHom y from
      congrArg Additive.ofMul this
    apply grp_cancel_mono i
    apply grp_cancel_mono j
    rw [Category.assoc, Category.assoc, he, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun t => CommGroupScheme.groupHom t ≫ T.geomT) h
  exact ⟨v, hcancel _ _ hv'⟩

include he in
/-- With the signed support equality, one comparison of normalizing points
works in both directions of the Weyl group equality. -/
private theorem compare (hj : IsClosedSubgroup j) (hH : IsConnectedReductive H)
    (hi : IsMaximalTorus i) (hS : IsSplitTorus S.toGrp)
    (hf : e ≫ geomTorusMap T.twistT.hom = e)
    (w : geometric T.Usc ⟶ S) (hw : w ≫ e = T.fixedMap) (c : T.Target)
    (hsupp : roots i = {χ | ∃ a : T.OrbitRoot, a.active c ∧ e ≫ a.α = χ})
    (r : MulAut T.Target) :
    (∃ n : rationalPoints H, T.Carries T (geomEquiv L.group (rationalPoints.map j n)) r) ↔
      r ∈ Subgroup.closure (T.signedReflections c) := by
  let φ := (geomEquiv L.group).toMonoidHom.comp (rationalPoints.map j)
  have hφ : Function.Injective φ := by
    have := hj.mono_overHom
    intro x y h
    exact (cancel_mono j.hom.hom).mp ((geomEquiv L.group).injective h)
  have ht (s : rationalPoints S.toGrp) : φ (rationalPoints.map i s) ∈ T.incl.range := by
    apply (WeylPoints.mem_range_carrier_iff T.R.t _).mp
    refine ⟨rationalPoints.map (CommGroupScheme.groupHom e) s, ?_⟩
    change (s ≫ (CommGroupScheme.groupHom e).hom.hom) ≫ T.geomT.hom.hom =
      (s ≫ i.hom.hom) ≫ j.hom.hom
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, he]
  obtain ⟨J, _, P, hP, hred⟩ := rootDatumExistence K H hH S hS i hi
  have key (a : J) (b : T.OrbitRoot) (hb : e ≫ b.α = P.root a) :
      ∃ (m : rationalPoints H) (σ : S ≅ S),
        IsNormalizingPoint i m σ ∧ characterAut σ = P.reflection a ∧
        ∀ v, T.Reflects b.endoPair v → T.Carries T (φ m) v := by
    obtain ⟨m, hm⟩ := hP.exists_normalizing_latticeReflectionIso i hS a
    obtain ⟨ν, hν⟩ := lift_coroot j e he hj hH hi hS hf w hw hP hred a
    have hv := prescribed_coroot j e w he hw b hm hb ν hν
    rw [hv] at hν
    exact ⟨m, _, hm, WeylPoints.characterAut_reflectionIso P hP.1 a,
      fun _ hr => carries_of_stable_reflection j e w he hw b hm hb hν hr⟩
  have hrange := hP.2.1.trans hsupp
  constructor
  · rintro ⟨n, hn⟩
    refine SignedWeyl.mem_of_carries P hH hi hS hφ ht hP ?_ (n := n) hn
    intro a
    have ha : P.root a ∈ Set.range P.root := ⟨a, rfl⟩
    rw [hrange] at ha
    obtain ⟨b, hb, heq⟩ := ha
    obtain ⟨m, σ, hm, hσ, hmr⟩ := key a b heq
    obtain ⟨d⟩ := T.nonempty_geom
    have hr := T.reflects_reflection b.endoPair (d.orbitProperties.2.2 b).2
    exact ⟨m, σ, hm, hσ, _, Subgroup.subset_closure ⟨b, hb, hr⟩, hmr _ hr⟩
  · intro hr
    induction hr using Subgroup.closure_induction with
    | mem v h =>
      obtain ⟨b, hb, hv⟩ := h
      have ha : e ≫ b.α ∈ Set.range P.root := by
        rw [hrange]
        exact ⟨b, hb, rfl⟩
      obtain ⟨a, hα⟩ := ha
      obtain ⟨m, _, _, _, hm⟩ := key a b hα.symm
      exact ⟨m, hm _ hv⟩
    | one =>
      refine ⟨1, ?_⟩
      rw [map_one, map_one]
      exact T.carries_one
    | mul x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx
      obtain ⟨n, hn⟩ := hy
      refine ⟨m * n, ?_⟩
      rw [map_mul, map_mul]
      exact hn.trans hm
    | inv x _ hx =>
      obtain ⟨m, hm⟩ := hx
      refine ⟨m⁻¹, ?_⟩
      rw [map_inv, map_inv]
      exact hm.symm

end Coroots

private theorem local_eq (A : MW.Frame L) (q : Geom L.group) (c : A.T.Target)
    (hc : A.T.Represents q c) :
    A.localWeyl q = Subgroup.closure (A.T.signedReflections c) := by
  have hq : q ∈ A.T.incl.range := by
    obtain ⟨x, hx, -⟩ := hc
    exact ⟨x, hx⟩
  obtain ⟨hH, S, i, e, w, hi, hS, he, hw⟩ := neutral_torus A hq
  have := hH.isAffineHom
  have hf : e ≫ geomTorusMap A.T.twistT.hom = e := by
    apply (torus_fixed_iff hq e).mp
    rw [← he, MW.Local.incl, ← Category.assoc]
    exact SubgroupFunctor.range_comp_le _ _
  have hsupp := signedSupport A.T q c hc _ (incl L q) (closed L q) (Iso.refl _)
    (Category.id_comp _) S i hi hS e w he hw
  ext r
  rw [← compare (incl L q) e he (closed L q) hH hi hS hf w hw c hsupp r]
  constructor
  · rintro ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hn⟩
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hn⟩

end ParameterRoots

/-- The neutral Weyl group is generated by the signed reflections of the
represented parameter in every frame. -/
theorem parameterRoots : ParameterRootsStatement := by
  intro F _ _ L A
  obtain ⟨d⟩ := A.T.nonempty_geom
  refine ⟨Finite.of_surjective d.orbitOf (fun a => ⟨_, d.orbitOf_idx a⟩), ?_,
    ParameterRoots.norm_central, ParameterRoots.local_eq A⟩
  intro a
  exact ⟨_, reflection_mem_weyl d.orbitProperties a,
    A.T.reflects_reflection a.endoPair (d.orbitProperties.2.2 a).2⟩

end Langlands.Stabilization.Descent.PrenormParameters
