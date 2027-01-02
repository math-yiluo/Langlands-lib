import Langlands.Stabilization.Descent.ParameterChambers
import Langlands.Stabilization.Descent.ParameterRootsProof
import Langlands.Stabilization.TwistedElliptic.MarkedAmbientFrame
import Langlands.Stabilization.TwistedElliptic.MarkedOrbits
import Langlands.Stabilization.TwistedElliptic.MWPositive
import Langlands.GroupScheme.Absolute.SmoothSubgroupPointComparison

/-! # The chamber of a geometric parameter and the positive correction -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.PrenormParameters

open GroupScheme TwistedElliptic StableParameters GaloisH1 GeometricRoot EndoscopicTorus
open MW.Neutral MW.Local Endoscopy.Weighted.DiagramPinnedNormalizerProof

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1800000

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L} {M : Model A D}

namespace ParameterChambers

local notation "K" => AlgebraicClosure F
local notation "B" => Spec (CommRingCat.of K)
local notation "E" => geomEquiv L.group
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

section Actions
open MarkedIndex

private theorem root_ext {a b : A.T.OrbitRoot} (h : a.α = b.α) : a = b := by
  obtain ⟨g⟩ := A.T.nonempty_geom
  have e : g.idx a.toRoot = g.idx b.toRoot := g.P.root.injective (by rw [g.root_idx, g.root_idx, h])
  exact (g.orbitOf_idx a).symm.trans ((congrArg g.orbitOf e).trans (g.orbitOf_idx b))

omit [NumberField F] in
/-- Lift a Weyl element through the twist-fixed normalizer and the norm quotient. -/
private theorem frame_exists (w : A.T.weyl) :
    ∃ f : MarkedIndex.Frame A.T A.T, points f.e = w.val ∧
      ∃ n, A.T.Carries A.T n w.val ∧ IsNormalizingPoint A.T.geomT ((E).symm n) f.t := by
  obtain ⟨n, hn, hn'⟩ := A.lifts w.val w.property
  obtain ⟨t, ht⟩ := hn.mem_normalizerPoints
  have hc (a : A.T.Points) : n * A.T.incl a * n⁻¹ = A.T.incl (points t a) := by
    have he := WeylPoints.conj_onPoints_of_isNormalizingPoint A.T.R.t _ t ht a
    rw [MulEquiv.apply_symm_apply] at he
    exact he
  have htw := twist_conjugate A.geometric A.geometric n hn' t hc
  obtain ⟨e, he⟩ := norm_iso t htw
  let f : MarkedIndex.Frame A.T A.T := ⟨t, e, htw, he,
    pairs_iff L.quasiSplit.isConnectedReductive A.T.R.t A.T.R.t t
      ((overClosure L.group).innerIso ((E).symm n)) ht⟩
  exact ⟨f, (f.carries n hc).unique A.geometric A.geometric hn, n, hn, ht⟩

private def frame (w : A.T.weyl) := (frame_exists (A := A) w).choose

private def move (w : A.T.weyl) (a : A.T.OrbitRoot) := (frame (A := A) w).orbit a

private theorem move_char (w : A.T.weyl) (a : A.T.OrbitRoot) :
    (move (A := A) w a).α = (frame (A := A) w).t.inv ≫ a.α := by
  unfold move
  rw [MarkedIndex.Frame.orbit_root, MarkedIndex.Frame.root_char]

/-- Any two lifts differ by a torus point, so the evaluation rule holds for both. -/
private theorem move_eval (w : A.T.weyl) (n : Geom L.group) (hn : A.T.Carries A.T n w.val)
    (a : A.T.OrbitRoot) (t u : A.T.Points) (he : n * A.T.incl t * n⁻¹ = A.T.incl u) :
    value (move (A := A) w a).α u = value a.α t := by
  let f := frame (A := A) w
  obtain ⟨m, hm, ht⟩ := (frame_exists (A := A) w).choose_spec.2
  have hc : m * A.T.incl t * m⁻¹ = A.T.incl (points f.t t) := by
    have h := WeylPoints.conj_onPoints_of_isNormalizingPoint A.T.R.t _ f.t ht t
    rw [MulEquiv.apply_symm_apply] at h
    exact h
  obtain ⟨s, hs⟩ := MW.Frame.diff_mem_torus (A := A) hn hm
  have hu : u = points f.t t := by
    apply A.geometric.1
    rw [← hc, show m * A.T.incl t * m⁻¹ =
      (m * n⁻¹) * (n * A.T.incl t * n⁻¹) * (m * n⁻¹)⁻¹ by group, he, ← hs,
      ← map_inv, ← map_mul, ← map_mul, mul_comm s, mul_inv_cancel_right]
  rw [hu, points_apply, ev_atGeom, move_char]
  change value (f.t.hom ≫ f.t.inv ≫ a.α) t = _
  rw [Iso.hom_inv_id_assoc]

private theorem move_active (w : A.T.weyl) (a : A.T.OrbitRoot) (m : A.T.Target) :
    (move (A := A) w a).active (w.val m) ↔ a.active m := by
  classical
  let f := frame (A := A) w
  have he : points f.e = w.val := (frame_exists (A := A) w).choose_spec.1
  change (f.orbit a).active (w.val m) ↔ _
  simp only [OrbitRoot.active, ← he, points_apply, ev_atGeom, f.orbit_norm, Iso.hom_inv_id_assoc,
    f.orbit_root, f.long]

private theorem move_one (a : A.T.OrbitRoot) : move (A := A) 1 a = a := by
  apply root_ext (A := A)
  exact ev_injective A.T.isTorus fun t => move_eval (A := A) 1 1 A.T.carries_one a t t (by simp)

private theorem move_mul (v w : A.T.weyl) (a : A.T.OrbitRoot) :
    move (A := A) (v * w) a = move (A := A) v (move (A := A) w a) := by
  obtain ⟨n, hn⟩ := w.property
  obtain ⟨m, hm⟩ := v.property
  apply root_ext (A := A)
  apply ev_injective A.T.isTorus
  intro u
  obtain ⟨s, hs, -⟩ := hm.2 u
  obtain ⟨t, ht, -⟩ := hn.2 s
  have h₁ : m * A.T.incl s * m⁻¹ = A.T.incl u := by rw [← hs]; group
  have h₂ : n * A.T.incl t * n⁻¹ = A.T.incl s := by rw [← ht]; group
  rw [move_eval (A := A) v m hm _ s u h₁, move_eval (A := A) w n hn a t s h₂]
  apply move_eval (A := A) (v * w) _ (hn.trans hm)
  rw [show m * n * A.T.incl t * (m * n)⁻¹ = m * (n * A.T.incl t * n⁻¹) * m⁻¹ by group,
    h₂, h₁]

private def weyl (A : MW.Frame L) : A.T.weyl →* Equiv.Perm A.T.OrbitRoot where
  toFun w :=
    { toFun := move (A := A) w
      invFun := move (A := A) w⁻¹
      left_inv a := by rw [← move_mul, inv_mul_cancel, move_one]
      right_inv a := by rw [← move_mul, mul_inv_cancel, move_one] }
  map_one' := Equiv.ext (move_one (A := A))
  map_mul' v w := Equiv.ext (move_mul (A := A) v w)

private def galois (A : MW.Frame L) (g : A.T.Geom) : Gal F →* Equiv.Perm A.T.OrbitRoot where
  toFun σ :=
    { toFun := g.galOrbit σ
      invFun := g.galOrbit σ⁻¹
      left_inv a := root_ext (A := A) (galCh_inv_self _ _ a.α)
      right_inv a := root_ext (A := A)
        ((characterLattice.galoisRepresentation F K A.T.R.T).self_inv_apply σ a.α) }
  map_one' := by
    apply Equiv.ext
    intro a
    apply root_ext (A := A)
    change galCh A.T.R.T 1 a.α = a.α
    rw [galCh, map_one]; rfl
  map_mul' σ τ := by
    apply Equiv.ext
    intro a
    apply root_ext (A := A)
    change galCh A.T.R.T (σ * τ) a.α = galCh A.T.R.T σ (galCh A.T.R.T τ a.α)
    rw [galCh, map_mul]; rfl

private theorem compatible (M : Model A D) (g : A.T.Geom) (σ : Gal F) (w : A.T.weyl)
    (a : A.T.OrbitRoot) : galois A g σ (weyl A w a) = weyl A (M.gal σ w) (galois A g σ a) := by
  obtain ⟨n, hn⟩ := w.property
  have hk : A.T.Carries A.T (σ • n) (M.gal σ w).val := by
    rw [M.gal_apply]; exact hn.galois_conj σ
  apply root_ext (A := A)
  apply ev_injective A.T.isTorus
  intro u
  obtain ⟨s, rfl⟩ := (MulAction.surjective σ : Function.Surjective (fun t : A.T.Points => σ • t)) u
  obtain ⟨t, ht, -⟩ := hn.2 s
  have he : n * A.T.incl t * n⁻¹ = A.T.incl s := by rw [← ht]; group
  have he' : (σ • n) * A.T.incl (σ • t) * (σ • n)⁻¹ = A.T.incl (σ • s) := by
    rw [A.T.incl_smul, A.T.incl_smul, ← smul_inv', ← smul_mul', ← smul_mul', he]
  change value (galCh A.T.R.T σ (move (A := A) w a).α) (σ • s) =
    value (move (A := A) (M.gal σ w) (g.galOrbit σ a)).α (σ • s)
  rw [move_eval (A := A) _ _ hk _ _ _ he']
  apply Units.ext
  exact (ev_galois σ _ s).trans ((congrArg (fun z : Kˣ => σ (z : K))
    (move_eval (A := A) w n hn a t s he)).trans (ev_galois σ _ t).symm)

end Actions

private theorem parabolic_eq {k : Type} [Field k] [IsAlgClosed k]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] [Smooth H.X.hom]
    (χ ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H) :
    Dynamic.parabolic χ = Dynamic.parabolic ψ ↔ ∀ x : rationalPoints H,
      x ∈ (Dynamic.parabolic χ).carrier (Over.mk (𝟙 _)) ↔
        x ∈ (Dynamic.parabolic ψ).carrier (Over.mk (𝟙 _)) := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have hχ := Dynamic.Affine.isRepresentedBy_parabolicHom χ
  have hψ := Dynamic.Affine.isRepresentedBy_parabolicHom ψ
  constructor
  · intro h x; rw [h]
  intro h
  exact le_antisymm ((Dynamic.parabolic_le_iff_algClosed_points χ hψ
    (Dynamic.Affine.isClosedSubgroup_parabolicHom ψ)).mpr fun x => (h x).mp)
    ((Dynamic.parabolic_le_iff_algClosed_points ψ hχ
      (Dynamic.Affine.isClosedSubgroup_parabolicHom χ)).mpr fun x => (h x).mpr)

section Directions
variable [IsAffineHom (overClosure L.group).X.hom]

/-- One direction in the geometric torus works at every lift of every parameter. -/
private structure Direction (A : MW.Frame L) where
  ν : cocharacterLattice (geometric A.T.R.T)
  reg : IsRegularCocharacter A.T.geomT ν
  par : SubgroupFunctor.range A.P.b = Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ A.T.geomT)
  fixed : ν ≫ geomTorusMap A.T.twistT.hom = ν

private theorem exists_direction (A : MW.Frame L) : Nonempty (Direction A) := by
  have h₁ : (1 : Geom L.group) ∈ A.T.incl.range := Subgroup.one_mem _
  obtain ⟨_, ξ, χ, hξ, hχ, hb⟩ := MW.Local.direction h₁
  have ht := A.P.pair.2.1
  have := ht.2.1.mono_overHom
  have := A.T.geom_maximal.2.1.mono_overHom
  have := L.reductiveClosure.smooth
  have : Smooth (geometric A.T.R.T).toGrp.X.hom := A.T.geom_split.smooth
  have : IsReduced (geometric A.T.R.T).toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _
      (geometric A.T.R.T).toGrp.X.hom
  have hle : SubgroupFunctor.range A.T.geomT ≤ SubgroupFunctor.range A.P.t := by
    apply SubgroupFunctor.range_le_of_algClosed_points ht.2.1
    intro x hx
    exact (mem_torus A x).mp ((WeylPoints.mem_range_carrier_iff _ x).mp hx)
  obtain ⟨f, hf⟩ := exists_lift_of_range_le A.P.t A.T.geomT hle
  let i := 𝟙 (overClosure L.group)
  have he : CommGroupScheme.groupHom (Additive.ofMul f) ≫ A.P.t = A.T.geomT ≫ i :=
    hf.trans (Category.comp_id _).symm
  obtain ⟨ν, hν, hνf⟩ := exists_factor L.reductiveClosure A.T.geomT A.T.geom_maximal i
    A.P.t (Additive.ofMul f) he ξ (CommGroupScheme.groupHom ξ ≫ A.P.t) (Category.comp_id _)
  have : LocallyOfFiniteType (overClosure L.group).X.hom := by infer_instance
  have hr := regular_of_factor ht.1.isRelativeTorus.isSplitTorus_of_isAlgClosed A.T.geom_split
    A.P.t i A.T.geomT (Additive.ofMul f) he hξ hνf
  refine ⟨⟨ν, hr, by rw [hν, hb], ?_⟩⟩
  have hc : SubgroupFunctor.range (CommGroupScheme.groupHom ν ≫ A.T.geomT) ≤
      SubgroupFunctor.range (C L 1).hom := by
    rw [hν, ← hχ, MW.Local.incl, ← Category.assoc]
    exact SubgroupFunctor.range_comp_le _ _
  have hx : SubgroupFunctor.range (CommGroupScheme.groupHom ν ≫ A.T.geomT) ≤
      endomorphismFixedSubgroup L.twistClosure.hom := by
    rw [(C L 1).represents.2] at hc
    exact fun U x h => (A.T.mem_fixed_iff_of_torus h₁
      (SubgroupFunctor.range_comp_le _ _ U h)).mpr (hc U h)
  rw [range_le_endomorphismFixedSubgroup_iff, Category.assoc, A.T.geomT_comp_geomTwist,
    ← Category.assoc] at hx
  exact congrArg Additive.ofMul (grp_cancel_mono A.T.geomT _ _ hx)

variable (d : Direction A)

private def positive (m : A.T.Target) : Set A.T.OrbitRoot :=
  {a | a.active m ∧ 0 < latticePairing (geometric A.T.R.T) a.α d.ν}

omit [NumberField F] in
/-- The rationality of the Borel makes the sign test Galois invariant, even
when the chosen cocharacter is moved. -/
private theorem gal_sign (σ : Gal F) (a : A.T.OrbitRoot) :
    0 < latticePairing (geometric A.T.R.T) (galCh A.T.R.T σ a.α) d.ν ↔
      0 < latticePairing (geometric A.T.R.T) a.α d.ν := by
  have := L.reductiveClosure.smooth
  have := L.quasiSplit.isConnectedReductive.isAffineHom
  let ρ := cocharacterLattice.galoisRepresentation F K A.T.R.T
  have hr : IsRegularCocharacter A.T.geomT (ρ σ d.ν) := by
    intro α hα
    rw [show latticePairing (geometric A.T.R.T) α (ρ σ d.ν) =
      latticePairing (geometric A.T.R.T) (galCh A.T.R.T σ⁻¹ α) d.ν from
      latticePairing_galoisRepresentation_right F K A.T.R.T σ α d.ν]
    exact d.reg _ ((mem_roots_galois_iff F K A.T.R.t σ⁻¹ α).mpr hα)
  have he : Dynamic.parabolic (CommGroupScheme.groupHom d.ν ≫ A.T.geomT) =
      Dynamic.parabolic (CommGroupScheme.groupHom (ρ σ d.ν) ≫ A.T.geomT) := by
    apply (parabolic_eq _ _).mpr
    intro x
    obtain ⟨y, rfl⟩ := (GaloisPointComparison.rationalConjugate F K L.group σ).surjective x
    have hy : E (GaloisPointComparison.rationalConjugate F K L.group σ y) = σ • E y :=
      GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate F K L.group σ y
    unfold ρ EndoscopicTorus.geomT
    rw [cocharacterLattice.galoisRepresentation_apply, cocharacterLattice.groupHom_transport_comp,
      Dynamic.parabolic_transportCocharacter_eq_descentTransport]
    change _ ↔ _ ∈ (SubgroupFunctor.galoisTransport F K L.group σ
      (Dynamic.parabolic (CommGroupScheme.groupHom d.ν ≫ A.T.geomT))).carrier pt
    rw [GaloisPointComparison.rationalConjugate_mem_galoisTransport_iff]
    change _ ∈ (Dynamic.parabolic (CommGroupScheme.groupHom d.ν ≫ A.T.geomT)).carrier pt ↔ _
    rw [← d.par, ← MW.Splitting.borel_mem, ← MW.Splitting.borel_mem, hy, A.rational]
  obtain ⟨g⟩ := A.T.nonempty_geom
  have ha : a.α ∈ roots A.T.geomT := by
    rw [← g.isRootDatum.2.1]
    exact ⟨_, g.root_idx a.toRoot⟩
  have hs := ((regularCocharacterBorel K _ L.reductiveClosure _ A.T.geomT A.T.geom_split
    A.T.geom_maximal).2.1 _ _ d.reg hr).mp he _
      ((mem_roots_galois_iff F K A.T.R.t σ a.α).mpr ha)
  exact hs.trans (by rw [show latticePairing (geometric A.T.R.T) (galCh A.T.R.T σ a.α)
    (ρ σ d.ν) = latticePairing (geometric A.T.R.T) a.α d.ν from
      latticePairing_galoisRepresentation F K A.T.R.T σ a.α d.ν])

private theorem image_iff {X : Type} (f : Equiv.Perm X) (S U : Set X) :
    f '' S = U ↔ ∀ x, x ∈ S ↔ f x ∈ U := by
  have he (x : X) : f x ∈ f '' S ↔ x ∈ S :=
    ⟨fun ⟨y, hy, h⟩ => f.injective h ▸ hy, fun h => ⟨_, h, rfl⟩⟩
  constructor
  · intro h x
    rw [← h, he]
  · intro h
    ext y
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [he, h]

private theorem based (M : Model A D) (g : A.T.Geom) (σ : Gal F) (m : A.T.Target) :
    galois A g σ '' positive d m = positive d (M.base σ m) := by
  classical
  apply (image_iff _ _ _).mpr
  intro a
  have hcentral : value (g.galOrbit σ a).normRoot (A.T.centralTwist D σ) = 1 := by
    obtain ⟨z, hz, hc⟩ := A.T.centralTwist_represents D A.geometric σ
    rw [← hc]
    apply (parameterRoots A).2.2.1
    rw [hz, Subgroup.mem_center_iff]
    exact fun x => (InnerFormTransport.commute_of_isCentralPoint (D.z_central σ) x).eq.symm
  change a.active m ∧ _ ↔ (g.galOrbit σ a).active (M.base σ m) ∧
    0 < latticePairing _ (galCh A.T.R.T σ a.α) d.ν
  rw [gal_sign, M.base_apply]
  apply and_congr_left'
  have hi : value (g.galOrbit σ a).normRoot (A.T.centralTwist D σ)⁻¹ = 1 := by
    change evHom _ _ = _
    rw [map_inv, show evHom (g.galOrbit σ a).normRoot (A.T.centralTwist D σ) = 1 from hcentral,
      inv_one]
  rw [OrbitRoot.active, OrbitRoot.active, ev_mul, hi, one_mul, ← Units.val_inj, ← Units.val_inj]
  change _ ↔ (value (galCh A.T.coinv σ a.normRoot) (σ • m) : K) =
    ((if (g.galRoot σ a.toRoot).Long then -1 else 1 : Kˣ) : K)
  rw [ev_galois, g.long_galRoot, ← σ.injective.eq_iff (a := (value a.normRoot m : K))]
  split <;> simp

variable {q : Geom L.group} {m : A.T.Target}

omit [IsAffineHom (overClosure L.group).X.hom] in
/-- A connected torus on which the twist is trivial lands in the neutral
centralizer for every parameter represented in the torus. -/
private theorem fixed_le (hq : q ∈ A.T.incl.range) {S : CommGroupScheme B}
    (hS : IsSplitTorus S.toGrp) (f : S ⟶ geometric A.T.R.T)
    (hf : f ≫ geomTorusMap A.T.twistT.hom = f) :
    SubgroupFunctor.range (CommGroupScheme.groupHom f ≫ A.T.geomT) ≤
      SubgroupFunctor.range (incl L q) := by
  have ht : SubgroupFunctor.range (CommGroupScheme.groupHom f ≫ A.T.geomT) ≤
      endomorphismFixedSubgroup L.twistClosure.hom := by
    rw [range_le_endomorphismFixedSubgroup_iff, Category.assoc, A.T.geomT_comp_geomTwist,
      ← Category.assoc]
    exact congrArg (fun u => CommGroupScheme.groupHom u ≫ A.T.geomT) hf
  have hl : SubgroupFunctor.range (CommGroupScheme.groupHom f ≫ A.T.geomT) ≤
      SubgroupFunctor.range (C L q).hom := by
    rw [(C L q).represents.2]
    exact fun U x h => (A.T.mem_fixed_iff_of_torus hq
      (SubgroupFunctor.range_comp_le _ _ U h)).mp (ht U h)
  obtain ⟨g, hg, -⟩ := IdentityComponent.existsUnique_factor_of_isSplitTorus (C L q).group
    hS ((C L q).closed.isRepresentedBy_range.liftOfLE _ hl)
  apply SubgroupFunctor.range_le_of_factor g
  rw [MW.Local.incl, ← Category.assoc, hg, (C L q).closed.isRepresentedBy_range.liftOfLE_comp]

/-- Compare the two induced Borels using the signed support on one common
maximal torus of the neutral group. -/
private theorem signs (hc : A.T.Represents q m) (ξ : cocharacterLattice (geometric A.T.R.T))
    (hr : IsRegularCocharacter A.T.geomT ξ) (hf : ξ ≫ geomTorusMap A.T.twistT.hom = ξ) :
    (∀ x : rationalPoints (identityComponent (C L q).group),
      x ≫ (incl L q).hom.hom ∈ (SubgroupFunctor.range A.P.b).carrier pt ↔
      x ≫ (incl L q).hom.hom ∈ (Dynamic.parabolic (CommGroupScheme.groupHom ξ ≫
        A.T.geomT)).carrier pt) ↔
    ∀ a : A.T.OrbitRoot, a.active m → (0 < latticePairing _ a.α d.ν ↔
      0 < latticePairing _ a.α ξ) := by
  have hq : q ∈ A.T.incl.range := by
    obtain ⟨x, hx, -⟩ := hc
    exact ⟨x, hx⟩
  have hH := (MW.Local.direction hq).1
  have := hH.isAffineHom
  have := hH.smooth
  have := L.reductiveClosure.smooth
  have := (closed L q).mono_overHom
  have := A.T.geom_maximal.2.1.mono_overHom
  have hχ := (closed L q).isRepresentedBy_range.liftOfLE_comp _
    (fixed_le hq isSplitTorus_gm d.ν d.fixed)
  have hψ := (closed L q).isRepresentedBy_range.liftOfLE_comp _
    (fixed_le hq isSplitTorus_gm ξ hf)
  obtain ⟨S, i, e, νS, hi, hS, he, hνS, hνSf, -⟩ :=
    Endoscopy.Weighted.DiagramPinnedNormalizerProof.exists_torus L.reductiveClosure
      A.T.geomT A.T.geom_split A.T.geom_maximal (incl L q) d.ν d.reg _ hχ
  obtain ⟨ξS, hξS, hξSf⟩ := exists_factor hH i hi (incl L q) A.T.geomT e he ξ _ hψ
  have hr₁ := regular_of_factor A.T.geom_split hS A.T.geomT (incl L q) i e he d.reg hνSf
  have hr₂ := regular_of_factor A.T.geom_split hS A.T.geomT (incl L q) i e he hr hξSf
  have hw₀ : A.T.fixedMap ≫ geomTorusMap A.T.twistT.hom = A.T.fixedMap := by
    rw [fixedMap, Category.assoc, ← r_twist_geom, ← Category.assoc,
      ← geomTorusMap_comp, A.T.j_twist]
  obtain ⟨w, hw⟩ := lift_torus_intersection hH (incl L q) (closed L q) i hi
    A.T.geomT A.T.geom_maximal.2.1 (CommGroupScheme.groupHom e) he.symm
    (CommGroupScheme.groupHom A.T.fixedMap) (fixed_le hq
      (Elliptic.DualRealization.isSplitTorus_algebraicClosure A.T.Usc A.T.torusUsc) _ hw₀)
  have hsupp := signedSupport A.T q m hc _ (incl L q) (closed L q) (Iso.refl _)
    (Category.id_comp _) S i hi hS e (Additive.ofMul w) he.symm (congrArg Additive.ofMul hw)
  have hb := (regularCocharacterBorel K _ hH S i hS hi).2.1 νS ξS hr₁ hr₂
  rw [hνS, hξS, hsupp, parabolic_eq] at hb
  simp only [Dynamic.parabolic_eq_comap_of_isClosedSubgroup _ _ (closed L q),
    hχ, hψ] at hb
  rw [d.par]
  refine hb.trans ?_
  constructor
  · intro h a ha
    have ht := h (e ≫ a.α) ⟨a, ha, rfl⟩
    simpa only [latticePairing_apply, ← Category.assoc, hνSf, hξSf] using ht
  · rintro h _ ⟨a, ha, rfl⟩
    simpa only [latticePairing_apply, ← Category.assoc, hνSf, hξSf] using h a ha

/-- Pull back the Borel by the normalizer point. Its direction is the
inverse transform, as is the character of a transported orbit root. -/
private theorem preserves_iff (hc : A.T.Represents q m) (w : A.T.weyl) (n : Geom L.group)
    (ht : IsNormalizingPoint A.T.geomT ((E).symm n) (frame (A := A) w).t) :
    A.Preserves n q ↔ weyl A w '' positive d m = positive d (w.val m) := by
  let f := frame (A := A) w
  let ξ := d.ν ≫ f.t.inv
  have hfix : ξ ≫ geomTorusMap A.T.twistT.hom = ξ := by
    have h : geomTorusMap A.T.twistT.hom ≫ f.t.inv =
        f.t.inv ≫ geomTorusMap A.T.twistT.hom := f.symm.twist
    unfold ξ
    rw [Category.assoc, ← h, ← Category.assoc, d.fixed]
  let u := (E).symm n
  have hi : A.T.geomT ≫ ((overClosure L.group).innerIso u⁻¹).hom =
      CommGroupScheme.groupHom f.t.inv ≫ A.T.geomT := ht.inv
  have he : (CommGroupScheme.groupHom d.ν ≫ A.T.geomT) ≫
      ((overClosure L.group).innerIso u⁻¹).hom = CommGroupScheme.groupHom ξ ≫ A.T.geomT := by
    rw [Category.assoc, hi]
    rfl
  have hp : Dynamic.parabolic (CommGroupScheme.groupHom ξ ≫ A.T.geomT) =
      (SubgroupFunctor.range A.P.b).comap ((overClosure L.group).innerIso u).hom := by
    rw [← he, ← smul_parabolic, ← d.par]
    change (SubgroupFunctor.range A.P.b).comap ((overClosure L.group).innerIso u⁻¹⁻¹).hom = _
    rw [inv_inv]
  have h := signs d hc ξ (regular_comp ht.inv d.reg) hfix
  rw [hp] at h
  have hmem (x : rationalPoints (overClosure L.group)) :
      x ∈ ((SubgroupFunctor.range A.P.b).comap ((overClosure L.group).innerIso u).hom).carrier pt ↔
      n * E x * n⁻¹ ∈ MW.borel A.P := by
    rw [SubgroupFunctor.mem_comap, comp_innerIso_hom, constantPoint_self,
      ← MW.Splitting.borel_mem A.P, map_mul, map_mul, map_inv, show E u = n from (E).apply_symm_apply n]
  refine Iff.trans ?_ (h.trans ?_)
  · constructor
    · intro k x
      rw [hmem, ← MW.Splitting.borel_mem A.P]
      exact (k _ ⟨_, ⟨x, rfl⟩, rfl⟩).symm
    · rintro k _ ⟨z, hz, rfl⟩
      obtain ⟨x, rfl⟩ := SubgroupFunctor.mem_range.mp
        (show z ∈ (SubgroupFunctor.range (incl L q)).carrier pt from hz)
      exact (hmem _).symm.trans ((k x).symm.trans (MW.Splitting.borel_mem A.P _).symm)
  · rw [image_iff]
    apply forall_congr'
    intro a
    change _ ↔ (a.active m ∧ 0 < latticePairing _ a.α d.ν ↔
      (move (A := A) w a).active (w.val m) ∧ 0 < latticePairing _ (move (A := A) w a).α d.ν)
    unfold ξ
    simp only [move_active, move_char, latticePairing_apply, Category.assoc d.ν]
    exact ⟨fun k => and_congr_right k, fun k ha =>
      ⟨fun h' => (k.mp ⟨ha, h'⟩).2, fun h' => (k.mpr ⟨ha, h'⟩).2⟩⟩

private theorem transport {r : Geom L.group} {b : A.T.Target}
    (hq : A.T.Represents q m) (hr : A.T.Represents r b) (w : A.T.weyl) (hw : w.val m = b) :
    weyl A w '' positive d m = positive d b ↔ A.Aligned q r w.val := by
  obtain ⟨n, hn, ht⟩ := (frame_exists (A := A) w).choose_spec.2
  have hp := preserves_iff d hq w n ht
  rw [hw] at hp
  rw [← hp]
  constructor
  · intro h
    obtain ⟨u, hu, he⟩ := A.lift hq hr w.property hw
    exact ⟨u, hu, (geometry A).conjugation (z := 1) (Subgroup.one_mem _)
      (he.trans (one_mul r).symm), h.change_lift hn hu⟩
  · rintro ⟨u, hu, -, h⟩
    exact h.change_lift hu hn

open MW.Frame Endoscopy

omit [IsAffineHom (overClosure L.group).X.hom] in
/-- The change of origin moves the representative by a central point.
The identity therefore aligns the old and new connected chambers. -/
private theorem base_lift (M : Model A D) (hq : A.T.Represents q m) (σ : Gal F) :
    ∃ r, A.T.Represents r (M.base σ m) ∧ A.Aligned (σ • q) r 1 := by
  refine ⟨(D.z σ)⁻¹ * (σ • q), ?_, 1, A.T.carries_one,
    (geometry A).conjugation (D.z_central σ) ?_, ?_⟩
  · obtain ⟨s, hs, hs'⟩ := A.T.centralTwist_represents D A.geometric σ
    obtain ⟨t, ht, ht'⟩ := hq.galois σ
    rw [M.base_apply]
    exact ⟨s⁻¹ * t, by rw [map_mul, map_inv, hs, ht], by rw [map_mul, map_inv, hs', ht']⟩
  · rw [inv_one, TwistedSpace.conj, inv_one, TwistedSpace.one_left, TwistedSpace.right_one,
      mul_inv_cancel_left]
  · intro g _; simp

omit [IsAffineHom (overClosure L.group).X.hom] in
private theorem equivariant (M : Model A D) (σ : Gal F) (m : A.T.Target) (w : A.T.weyl)
    (hw : w ∈ M.central m) : M.gal σ w ∈ M.central (M.base σ m) := by
  obtain ⟨q, hq⟩ := A.has_representative m
  obtain ⟨r, hr, h⟩ := base_lift M hq σ
  rw [M.central_iff _ _ hr, M.gal_apply]
  simpa only [inv_one, one_mul, mul_one] using h.conj_local
    ((geometry A).galois_local σ ((M.central_iff _ _ hq w).mp hw))

private theorem adjust (M : Model A D) (m : A.T.Target) (w : A.T.weyl) :
    ∃! a : M.central m, weyl A (a.val * w) '' positive d (w.val⁻¹ m) = positive d m := by
  obtain ⟨q, hq⟩ := A.has_representative (w.val⁻¹ m)
  obtain ⟨r, hr⟩ := A.has_representative m
  have hw : w.val (w.val⁻¹ m) = m := w.val.apply_symm_apply m
  obtain ⟨n, hn, he⟩ := A.lift hq hr w.property hw
  have hi := (geometry A).conjugation (z := 1) (Subgroup.one_mem _) (he.trans (one_mul r).symm)
  obtain ⟨v, hv, hv'⟩ := (geometry A).correct (mem_of_represents hq) (mem_of_represents hr) hn hi
  let u : A.T.weyl := ⟨v * w.val⁻¹, A.T.weyl.mul_mem hv.weyl (A.T.weyl.inv_mem w.property)⟩
  let a : M.central m := ⟨u, (M.central_iff _ _ hr u).mpr hv'⟩
  have hab (b : M.central m) :
      weyl A (b.val * w) '' positive d (w.val⁻¹ m) = positive d m ↔
        A.Aligned q r (b.val.val * w.val) := by
    apply transport d hq hr (b.val * w)
    change b.val.val (w.val (w.val⁻¹ m)) = m
    rw [hw]
    exact (geometry A).local_fixes hr ((M.central_iff _ _ hr _).mp b.property)
  refine ⟨a, (hab a).mpr ?_, ?_⟩
  · change A.Aligned q r (v * w.val⁻¹ * w.val)
    rwa [inv_mul_cancel_right]
  · intro b hb
    have hmem : b.val.val * w.val * w.val⁻¹ ∈ A.localWeyl r := by
      rw [mul_inv_cancel_right]
      exact (M.central_iff _ _ hr _).mp b.property
    have heq := hv.unique_coset ((hab b).mp hb) (geometry A) (mem_of_represents hr) hv' hmem
    apply Subtype.ext
    apply Subtype.ext
    change b.val.val = v * w.val⁻¹
    rw [← heq, mul_inv_cancel_right]

private def chambers (M : Model A D) (g : A.T.Geom) : Chambers M.coords where
  positive := positive d
  weyl := weyl A
  galois := galois A g
  compatible := compatible M g
  based := based d M g
  fixed m w hw := by
    obtain ⟨q, hq⟩ := A.has_representative m
    exact (geometry A).local_fixes hq ((M.central_iff _ _ hq w).mp hw)
  equivariant := equivariant M
  adjust := adjust d M

variable (g : A.T.Geom)

private theorem carries (M : Model A D) (w : A.T.weyl) (m n : A.T.Target) (q r : Geom L.group)
    (hq : A.T.Represents q m) (hr : A.T.Represents r n) :
    (chambers d M g).Carries w m n ↔ w.val m = n ∧ A.Aligned q r w.val :=
  and_congr_right (transport d hq hr w)

private theorem normalized (C : Comparison M) (p : MW.Raw A D) :
    (chambers d M g).Normalized (C.pair p) ↔ p.Positive := by
  obtain ⟨q, hq⟩ := A.has_representative p.mu
  have hq' : A.T.Represents q (C.pair p).mu := by rw [C.mu]; exact hq
  rw [MW.Raw.positive_iff (geometry A) hq, Chambers.Normalized]
  apply forall_congr'
  intro σ
  obtain ⟨r, hr, h⟩ := base_lift M hq' σ
  have hf : ((C.pair p).omega σ : A.T.weyl).val (M.base σ (C.pair p).mu) =
      (C.pair p).mu := (C.pair p).fixes σ
  refine (carries d g M _ _ _ _ _ hr hq').trans ?_
  rw [and_iff_right hf, C.omega]
  exact ⟨fun k => by simpa only [mul_one] using h.trans k,
    fun k => by simpa only [inv_one, mul_one] using h.symm.trans k⟩

private theorem normalize (C : Comparison M) (p r : MW.Raw A D) :
    (chambers d M g).normalize (C.pair p) = C.pair r ↔ p.SameCosets r ∧ r.Positive := by
  let H := chambers d M g
  rw [C.cosets, ← normalized d g C r]
  constructor
  · intro he
    rw [← he]
    exact ⟨⟨rfl, fun σ => H.correct_mem _ _⟩, H.normalize_normalized _⟩
  · rintro ⟨⟨he, ha⟩, hr⟩
    exact (hr.eq_normalize he.symm ha).symm

end Directions

end ParameterChambers

open ParameterChambers in
/-- The induced chamber and the geometric positive correction agree with
chamber transport and normalization in descent coordinates. -/
theorem parameterChambers : ParameterChambersStatement := by
  intro F _ _ L G θ A D M C
  have := EndoscopicTorus.isAffineHom_overClosure (L := L)
  obtain ⟨d⟩ := exists_direction A
  obtain ⟨g⟩ := A.T.nonempty_geom
  exact ⟨⟨chambers d M g, ⟨d.ν, d.reg, d.par, fun _ _ => Iff.rfl⟩,
    move_eval, fun _ _ => rfl, carries d g M, normalized d g C, normalize d g C⟩⟩

end Langlands.Stabilization.Descent.PrenormParameters
