import Langlands.Endoscopy.Weighted.DiagramLeviRealization
import Langlands.Endoscopy.Weighted.LocalExponentialProof
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Langlands.Endoscopy.TwistedSpaceChart

/-! # The rational Levi chart and finite order in the ambient realization (proof) -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField LocalGalois Langlands.AlgebraicGeometry.PointTopology
open LocalExp GaloisPointComparison Langlands.Endoscopy.Weighted.Unramified

set_option backward.isDefEq.respectTransparency false

universe a b d e m v

attribute [local instance] diagramTopology

namespace LeviRealization

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- The torus estimate of the local exponential theorem, applied to the
eigenvalues of a topologically nilpotent tangent vector. -/
private theorem tangent_bound {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [Smooth G.X.hom] (hb : WaldspurgerGroupBound F G)
    {X : Additive (lieKernel G F)} (ht : IsTopNilpotent G X) {R : ℝ} (hr : 0 < R) (hr1 : R < 1) :
    letI := localNormedField F
    letI := spectralNorm.normedField F (AlgebraicClosure F)
    R ^ (residueChar F - 1) = ‖(residueChar F : F)‖ →
    ∀ n (ρ : MatrixRepresentation G (Fin n)) (z : AlgebraicClosure F),
      ((ρ.kernelDifferential F X).charpoly.map (algebraMap F (AlgebraicClosure F))).IsRoot z →
      ‖z‖ < R := by
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let := spectralNorm.normedField F (AlgebraicClosure F)
  let := spectralNorm.normedAlgebra F (AlgebraicClosure F)
  let : IsUltrametricDist (AlgebraicClosure F) := IsUltrametricDist.of_normedAlgebra F
  intro hrp n ρ z hz
  have hz1 := norm_root_lt_one (ht n ρ) hz
  rw [← Matrix.charpoly_map] at hz
  obtain ⟨T, j, hj, Y, hY⟩ := tangent_root_on_torus ρ X.toMul hz
  obtain ⟨L, _, _, hfin, hgal, hsplit⟩ := torusFiniteGaloisSplitting F T.toGrp hj.1
  let f : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  obtain ⟨e, _, he, _, hnum⟩ := lattice_bound (K := F) (L := L) (T := T) hb j hj.2.1 f hsplit
  let := Ramification.Wintenberger.localField_isPerfectResidueLocalField F
  exact torus_tangent_estimate (K := F) (L := L) (T := T) (ρ.restrict j)
    (residue_norm_lt_one F) (norm_pow_le_of_ord F (p := residueChar F) he)
    hnum hr hr1 hrp f hsplit Y z hY hz1

set_option maxHeartbeats 1600000 in
/-- Under the group bound there is no rational point of order the residue
characteristic. -/
theorem eq_one_of_pow_residueChar {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) [IsAffineHom G.X.hom] (hb : WaldspurgerGroupBound F G)
    (v : rationalPoints G) (hv : v ^ residueChar F = 1) : v = 1 := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  have hpow : ∀ m, 1 ≤ m → v ^ (residueChar F ^ m) = 1 := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, pow_one, pow_mul, hv, one_pow]
  have htop : IsTopUnipotent (residueChar F) v :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun m hm => (hpow m hm).symm⟩)
  obtain ⟨X, ⟨hXn, hXe⟩, -⟩ := (localExponential F G hG hb).2 v htop
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let := local_nonarchimedean F
  let := spectralNorm.normedField F (AlgebraicClosure F)
  let := spectralNorm.normedAlgebra F (AlgebraicClosure F)
  let : IsUltrametricDist (AlgebraicClosure F) := IsUltrametricDist.of_normedAlgebra F
  obtain ⟨R, hr, hr1, hrp⟩ := exists_radius F
  have hp := residue_norm_lt_one F
  have hfac := factorial_bound (norm_nat_lt_one hp) hr hr1.le hrp
  apply rational_ext v 1
  intro n ρ
  obtain ⟨y, hy, hl⟩ := forward_spectral (E := AlgebraicClosure F) hr hr1.le hfac hp _
    (tangent_bound hb hXn hr hr1 hrp n ρ)
  rw [hy.unique (hXe n ρ)] at hl
  have h0 : ρ.kernelDifferential F X = 0 := by
    refine tendsto_nhds_unique hl (tendsto_const_nhds.congr'
      (eventually_atTop.2 ⟨1, fun m hm => ?_⟩))
    dsimp only
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hpow m hm, map_one, Units.val_one, sub_self,
      smul_zero]
  have h1 := hXe n ρ
  rw [h0] at h1
  rw [map_one, Units.val_one]
  have h2 : HasSum (fun m : ℕ => (m.factorial : F)⁻¹ • (0 : Matrix (Fin n) (Fin n) F) ^ m) 1 := by
    convert hasSum_single (f := fun m : ℕ =>
      (m.factorial : F)⁻¹ • (0 : Matrix (Fin n) (Fin n) F) ^ m) 0
      (fun m hm => by rw [zero_pow hm, smul_zero]) using 1
    simp
  exact h1.unique h2

/-- Under the group bound every rational point of finite order has order
prime to the residue characteristic. -/
theorem diagramTorsion_of_isOfFinOrder {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) [IsAffineHom G.X.hom] (hb : WaldspurgerGroupBound F G)
    (u : rationalPoints G) (hu : IsOfFinOrder u) : DiagramTorsion (residueChar F) u := by
  have hp : (residueChar F).Prime := Fact.out
  refine ⟨orderOf u, hu.orderOf_pos, ?_, pow_orderOf_eq_one u⟩
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  rintro ⟨k, hk⟩
  have hv : (u ^ k) ^ residueChar F = 1 := by
    rw [← pow_mul, mul_comm, ← hk, pow_orderOf_eq_one]
  have h1 := eq_one_of_pow_residueChar hG hb _ hv
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have := hu.orderOf_pos
      rw [hk, h, mul_zero] at this
      exact absurd this (lt_irrefl 0)
    · exact h
  have hle := orderOf_le_of_pow_eq_one hk0 h1
  have h2 := hp.two_le
  rw [hk] at hle
  nlinarith

section Coset

variable {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- The embedding of rational points into points over the separable closure
is injective. -/
theorem twistRationalMap_injective (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] : Function.Injective (twistRationalMap F G) :=
  (GaloisPoint.extend_injective F (SeparableClosure F) G).comp (rationalCoeffEquiv F G).injective

theorem diagram_twistRationalMap_injective (D : DiagramReference F) :
    Function.Injective (twistRationalMap F D.G) :=
  letI : IsAffineHom D.G.X.hom := D.redG.isAffineHom
  letI : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
  twistRationalMap_injective D.G

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- Points coming from rational points are Galois fixed. -/
theorem smul_twistRationalMap (G : GroupScheme (Spec (CommRingCat.of F)))
    (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F) (g : rationalPoints G) :
    σ • twistRationalMap F G g = twistRationalMap F G g :=
  GaloisPoint.conjugate_extend F (SeparableClosure F) G σ _

/-- A point of the twisted space is rational in the chart with geometric
origin exactly when it lies in the rational coset of the integral origin. -/
theorem rational_iff_mem_coset (O : DiagramOrigin Z B) (δ : X) :
    Z.Rational ((B.chart O.δ).symm δ) ↔
      δ ∈ twistedCoset B (twistRationalMap F D.G).range (B.left O.x O.δ) := by
  constructor
  · intro h
    have hδ : B.left ((B.chart O.δ).symm δ) O.δ = δ := (B.chart O.δ).apply_symm_apply δ
    have hw : (B.chart O.δ).symm δ * O.x⁻¹ ∈
        GaloisPoint.fixedSubgroup F (SeparableClosure F) D.G := by
      intro σ
      change σ • ((B.chart O.δ).symm δ * O.x⁻¹) = (B.chart O.δ).symm δ * O.x⁻¹
      have hc := Subgroup.mem_center_iff.mp (Z.center σ)
      rw [smul_mul', smul_inv', h σ, O.rational σ, mul_inv_rev, ← hc ((B.chart O.δ).symm δ),
        mul_assoc, ← mul_assoc _ O.x⁻¹, ← hc O.x⁻¹, mul_inv_cancel_right]
    let : IsAffineHom D.G.X.hom := D.redG.isAffineHom
    let : IsAffine D.G.X.left := isAffine_of_isAffineHom D.G.X.hom
    obtain ⟨c, hc⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (SeparableClosure F) D.G
      ((B.chart O.δ).symm δ * O.x⁻¹)).mpr hw
    refine ⟨twistRationalMap F D.G ((rationalCoeffEquiv F D.G).symm c), ⟨_, rfl⟩, ?_⟩
    have hj : twistRationalMap F D.G ((rationalCoeffEquiv F D.G).symm c) =
        (B.chart O.δ).symm δ * O.x⁻¹ := by
      change GaloisPoint.extend F (SeparableClosure F) D.G
        (rationalCoeffEquiv F D.G ((rationalCoeffEquiv F D.G).symm c)) = _
      rw [MulEquiv.apply_symm_apply, hc]
    change B.left _ (B.left O.x O.δ) = δ
    rw [hj, ← B.mul_left, inv_mul_cancel_right, hδ]
  · rintro ⟨w, ⟨g, rfl⟩, hδ⟩
    have hs : (B.chart O.δ).symm δ = twistRationalMap F D.G g * O.x := by
      rw [Equiv.symm_apply_eq, ← hδ]
      change B.left _ (B.left O.x O.δ) = B.left _ O.δ
      rw [B.mul_left]
    rw [hs]
    intro σ
    have hc := Subgroup.mem_center_iff.mp (Z.center σ)
    rw [smul_mul', smul_twistRationalMap, O.rational σ, ← mul_assoc, hc, mul_assoc]

end Coset

section Levi

variable {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O}

/-- The geometric point of a translate of the common origin. -/
theorem geometric_left_origin (M : DiagramLeviModel C) (u : rationalPoints D.G) :
    C.coordinates.geometric (P.L.P.left (M.f u) M.origin) =
      B.left (twistRationalMap F D.G u) (B.left O.x O.δ) := by
  rw [C.coordinates.left, M.geometric, M.integral]

/-- Every Levi point is a translate of the common origin by a rational point. -/
theorem exists_left_origin (M : DiagramLeviModel C) (x : P.L.X) :
    ∃ u, P.L.P.left (M.f u) M.origin = x := by
  obtain ⟨c, rfl⟩ := (P.L.P.left_bijective M.origin).surjective x
  exact ⟨M.f.symm c, by rw [MulEquiv.apply_symm_apply]⟩

theorem geometric_injective (M : DiagramLeviModel C) :
    Function.Injective C.coordinates.geometric := by
  intro x y h
  obtain ⟨u, rfl⟩ := exists_left_origin M x
  obtain ⟨w, rfl⟩ := exists_left_origin M y
  rw [geometric_left_origin, geometric_left_origin] at h
  rw [diagram_twistRationalMap_injective D ((B.left_bijective _).injective h)]

/-- The rational coset of the integral origin is the image of the Levi. -/
theorem mem_coset_iff_exists (M : DiagramLeviModel C) (δ : X) :
    δ ∈ twistedCoset B (twistRationalMap F D.G).range (B.left O.x O.δ) ↔
      ∃ x, C.coordinates.geometric x = δ := by
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨_, geometric_left_origin M u⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := exists_left_origin M x
    exact ⟨_, ⟨u, rfl⟩, (geometric_left_origin M u).symm⟩

/-- The Levi points correspond bijectively to the rational points of the chart. -/
theorem chart_bijective (M : DiagramLeviModel C) :
    Function.Bijective (fun x : P.L.X =>
      (⟨C.coordinates.geometric x, C.source_rational x⟩ :
        {δ : X // Z.Rational ((B.chart O.δ).symm δ)})) := by
  refine ⟨fun x y h => geometric_injective M (congrArg Subtype.val h), ?_⟩
  rintro ⟨δ, hδ⟩
  obtain ⟨x, rfl⟩ := (mem_coset_iff_exists M δ).mp ((rational_iff_mem_coset O δ).mp hδ)
  exact ⟨x, rfl⟩

/-- The ambient point attached to a point of the twisted space through the
inverse of the geometric Levi coordinate. -/
def levelPoint (M : DiagramLeviModel C) (δ : X) : P.R.X :=
  letI : Nonempty P.L.X := ⟨M.origin⟩
  P.L.incl (Function.invFun C.coordinates.geometric δ)

theorem levelPoint_geometric (M : DiagramLeviModel C) (x : P.L.X) :
    levelPoint M (C.coordinates.geometric x) = P.L.incl x := by
  let : Nonempty P.L.X := ⟨M.origin⟩
  unfold levelPoint
  exact congrArg P.L.incl (Function.leftInverse_invFun (geometric_injective M) x)

/-- The Levi inclusion intertwines right translations. -/
theorem incl_right (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O) (x : P.L.X) (c : P.M) :
    P.L.incl (P.L.P.right x c) = P.R.space.right (P.L.incl x) c.val := by
  have he := P.L.conj c (P.L.P.left c x)
  rw [TwistedSpace.conj, ← P.L.P.mul_left, inv_mul_cancel, P.L.P.one_left,
    C.coordinates.incl, TwistedSpace.conj, ← P.R.space.mul_left, inv_mul_cancel,
    P.R.space.one_left] at he
  exact he

/-- The rational Levi in the ambient space determined by a Levi model. -/
def rationalLevi (M : DiagramLeviModel C) (T : HyperspecialTwistData D.M B)
    (hT : T.origin = B.left O.x O.δ) : RationalLevi P T where
  f := P.M.subtype.comp M.f.toMonoidHom
  injective := Subtype.val_injective.comp M.f.injective
  image := by
    ext g
    constructor
    · rintro ⟨u, rfl⟩
      exact (M.f u).property
    · intro hg
      refine ⟨M.f.symm ⟨g, hg⟩, ?_⟩
      change (M.f (M.f.symm ⟨g, hg⟩)).val = g
      rw [MulEquiv.apply_symm_apply]
  intersection := by
    ext u
    exact M.intersection u
  point := levelPoint M
  faithful := by
    intro δ hδ δ' hδ' h
    rw [hT, mem_coset_iff_exists M] at hδ hδ'
    obtain ⟨x, rfl⟩ := hδ
    obtain ⟨x', rfl⟩ := hδ'
    rw [levelPoint_geometric, levelPoint_geometric] at h
    rw [P.L.injective h]
  origin := by
    rw [hT, ← M.integral, levelPoint_geometric, M.ambient]
  left := by
    intro g δ hδ
    rw [hT, mem_coset_iff_exists M] at hδ
    obtain ⟨x, rfl⟩ := hδ
    show levelPoint M _ = P.R.space.left (M.f g).val (levelPoint M _)
    rw [← M.geometric, ← C.coordinates.left, levelPoint_geometric, levelPoint_geometric,
      C.coordinates.incl]
  right := by
    intro g δ hδ
    rw [hT, mem_coset_iff_exists M] at hδ
    obtain ⟨x, rfl⟩ := hδ
    show levelPoint M _ = P.R.space.right (levelPoint M _) (M.f g).val
    rw [← M.geometric, ← C.coordinates.right, levelPoint_geometric, levelPoint_geometric,
      incl_right C]

end Levi

section Ambient

/-- One step of the power of a translate in a multiplicative chart. -/
private theorem chart_pow_step {G : Type*} [Group G] {Y : Type*} {J : Type*} [Group J]
    {B : TwistedSpace G Y} {i : G →* J} {z : Y → J} (hz : MultiplicativeChart B i z)
    (o : Y) (c g : G) (n : ℕ) (hh : z (B.left c o) ^ n = i g * z o ^ n) :
    z (B.left c o) ^ (n+1) = i (c * B.ad o g) * z o ^ (n+1) := by
  have h : z o * i g = i (B.ad o g) * z o := by
    rw [← hz.right, B.right_eq_left_ad, hz.left]
  rw [pow_succ', hh, hz.left, pow_succ', map_mul]
  rw [mul_assoc, ← mul_assoc (z o) (i g), h, mul_assoc, mul_assoc]

/-- A power of a translate differs from the power of the origin by a group
element. -/
theorem chart_pow_left {G : Type*} [Group G] {Y : Type*} {J : Type*} [Group J]
    {B : TwistedSpace G Y} {i : G →* J} {z : Y → J} (hz : MultiplicativeChart B i z)
    (o : Y) (c : G) (n : ℕ) : ∃ g, z (B.left c o) ^ n = i g * z o ^ n := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨c * B.ad o g, chart_pow_step hz o c g n hg⟩

variable {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O}

/-- Geometric finite order of a Levi point gives prime-to-`p` torsion of its
ambient realization. -/
theorem ambient_torsion [IsAffineHom D.G.X.hom] (hb : WaldspurgerGroupBound F D.G)
    (M : DiagramLeviModel C) (hU : Nonempty (AmbientUnitPosition P R.i R.x)) (x : P.L.X)
    (hx : IsOfFinOrder (diagramTwistedCoordinate B O.δ (C.coordinates.geometric x))) :
    DiagramTorsion (residueChar F) (R.x (P.L.incl x)) := by
  obtain ⟨U⟩ := hU
  obtain ⟨δ₀, -, k, hk, hpk, hk'⟩ := U.power
  obtain ⟨g₀, -, hg₀⟩ := Subgroup.mem_map.mp hk'
  have hchart : MultiplicativeChart P.R.space R.i R.x := ⟨R.compatible.left, R.compatible.right⟩
  have hi : Function.Injective R.i := R.compatible.embedding.injective
  -- a prime-to-`p` power of the ambient point lies in the image of the group
  obtain ⟨g, hwk⟩ : ∃ g, R.x (P.L.incl x) ^ k = R.i g := by
    obtain ⟨c₀, hc₀⟩ := (P.R.space.left_bijective δ₀).surjective (P.L.incl x)
    change P.R.space.left c₀ δ₀ = P.L.incl x at hc₀
    obtain ⟨g₁, hg₁⟩ := chart_pow_left hchart δ₀ c₀ k
    exact ⟨g₁ * g₀, by rw [← hc₀, hg₁, ← hg₀, map_mul]⟩
  -- the ambient point commutes with the split torus
  obtain ⟨u₀, hu₀⟩ := exists_left_origin M x
  have hincl : P.L.incl x = P.R.space.left (M.f u₀).val P.R.point := by
    rw [← hu₀, C.coordinates.incl, M.ambient]
  have hcomm : ∀ s ∈ P.split, Commute (R.i s) (R.x (P.L.incl x)) := by
    intro s hs
    have h1 : Commute s (M.f u₀).val := by
      have hm := (M.f u₀).property
      generalize (M.f u₀).val = y at hm ⊢
      rw [P.levi] at hm
      exact Subgroup.mem_centralizer_iff.mp hm s hs
    have h2 : Commute (R.i s) (R.x P.R.point) := by
      have h := M.split hs
      change P.R.space.right (P.R.space.left s⁻¹ P.R.point) s = P.R.point at h
      have h' := congrArg R.x h
      rw [R.compatible.right, R.compatible.left, map_inv] at h'
      refine (?_ : R.x P.R.point * R.i s = R.i s * R.x P.R.point).symm
      calc R.x P.R.point * R.i s = R.i s * ((R.i s)⁻¹ * R.x P.R.point * R.i s) := by group
        _ = R.i s * R.x P.R.point := by rw [h']
    rw [hincl, R.compatible.left]
    exact (h1.map R.i).mul_right h2
  have hg : g ∈ P.M := by
    rw [P.levi]
    refine Subgroup.mem_centralizer_iff.mpr fun s hs => hi ?_
    have hsg := (hcomm s hs).pow_right k
    rw [hwk] at hsg
    rw [map_mul, map_mul]
    exact hsg
  -- finite order of the ambient point through the common power
  obtain ⟨mm, hmm, hcommon⟩ := C.coordinates.common
  obtain ⟨c, hc1, hc2⟩ := hcommon x
  obtain ⟨n, hn, hn'⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have hcn : c ^ n = 1 := by
    have h1 : SemidirectProduct.inl (C.coordinates.f c ^ n) =
        (SemidirectProduct.inl 1 : D.G.affinePoints (CommAlgCat.of F (SeparableClosure F)) ⋊[
          MonoidHom.id (MulAut _)] MulAut _) := by
      rw [map_pow, ← hc2, ← pow_mul, mul_comm, pow_mul, hn', one_pow, map_one]
    have h2 := SemidirectProduct.inl_injective h1
    rw [← MulEquiv.apply_symm_apply M.f c, M.geometric, ← map_pow] at h2
    have h3 := diagram_twistRationalMap_injective D (h2.trans (map_one _).symm)
    rw [← MulEquiv.apply_symm_apply M.f c, ← map_pow, h3, map_one]
  have hgfin : g ^ (mm * n) = 1 := by
    apply hi
    rw [map_pow, ← hwk, ← pow_mul, mul_comm k, pow_mul, pow_mul, hc1, ← map_pow,
      ← Subgroup.coe_pow, hcn, Subgroup.coe_one, map_one, one_pow]
  have hufin : IsOfFinOrder (M.f.symm ⟨g, hg⟩) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨mm * n, Nat.mul_pos hmm hn, ?_⟩
    apply M.f.injective
    rw [map_pow, MulEquiv.apply_symm_apply, map_one]
    exact Subtype.ext (by rw [Subgroup.coe_pow, hgfin, Subgroup.coe_one])
  obtain ⟨r, hr, hpr, hur⟩ := diagramTorsion_of_isOfFinOrder D.redG hb _ hufin
  have hgr : g ^ r = 1 := by
    have h := congrArg (fun u => (M.f u).val) hur
    simp only [map_pow, MulEquiv.apply_symm_apply, map_one, Subgroup.coe_pow,
      Subgroup.coe_one] at h
    exact h
  refine ⟨k * r, Nat.mul_pos hk hr, Nat.Coprime.mul_right hpk hpr, ?_⟩
  rw [pow_mul, hwk, ← map_pow, hgr, map_one]

end Ambient

end LeviRealization

open LeviRealization in
/-- The rational Levi chart and finite order in the ambient realization. -/
theorem diagramLeviRealization : DiagramLeviRealizationStatement.{a,b,d,e,m,v} := by
  intro F _ _ _ _ _ D hb p
  let : IsAffineHom D.G.X.hom := D.redG.isAffineHom
  refine ⟨fun u hu => diagramTorsion_of_isOfFinOrder D.redG hb u hu, ?_⟩
  intro Z X B O P H _ _ _ _ R C M T hT hU j
  exact ⟨chart_bijective M, fun x hx => ambient_torsion hb M hU x hx,
    rationalLevi M T hT, fun u => rfl, fun x => levelPoint_geometric M x,
    fun δ => by rw [hT]; exact rational_iff_mem_coset O δ⟩

end Langlands.Endoscopy.Weighted
