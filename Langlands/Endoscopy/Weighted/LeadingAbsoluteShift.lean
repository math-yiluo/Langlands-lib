import Langlands.Endoscopy.Weighted.LeadingAbsolute
import Langlands.Endoscopy.Weighted.FacetOriginFixerIntegral
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.LocalField.SeparableClosureRationalValue
import Langlands.Endoscopy.Weighted.ToralLeviDirectionProof

/-! # Translating the geometric Lie filtration to the origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} (C : Chart R P)

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

attribute [local instance] affineBaseChange

omit [Finite k] in
/-- The valuation of a unit of the separable closure is a real number. -/
theorem ord_unit_ne_top (u : Kˣ) : ord (u : K) ≠ ⊤ := by
  rw [Ne, AddValuation.top_iff]
  exact u.ne_zero

omit [Finite k] in
/-- The valuation on the units of the separable closure, as an additive map to `ℝ`. -/
def unitOrd : Additive Kˣ →+ ℝ where
  toFun u := (ord (u.toMul : K)).untop (ord_unit_ne_top u.toMul)
  map_zero' := by
    apply WithTop.coe_injective
    simp
  map_add' u w := by
    apply WithTop.coe_injective
    simp [AddValuation.map_mul]

omit [Finite k] in
theorem coe_unitOrd (u : Additive Kˣ) : ((unitOrd (F := F) u : ℝ) : WithTop ℝ) = ord (u.toMul : K) :=
  WithTop.coe_untop _ _

/-- A geometric torus point whose character values have prescribed rational valuations. -/
theorem Chart.exists_shift_point (v : ToralPoint D ℚ) :
    ∃ h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      ∀ χ : D.X, ord (Lie.characterValue (C.L.weight χ) h : K) = ((v χ : ℚ) : ℝ) := by
  classical
  let b := Module.Free.chooseBasis ℤ D.X
  have hx (j : Module.Free.ChooseBasisIndex ℤ D.X) := LocalField.exists_ord_eq_rat (F := F) (v (b j))
  choose x hx0 hxv using hx
  let φ' : D.X →ₗ[ℤ] Additive Kˣ := b.constr ℤ fun j => Additive.ofMul (Units.mk0 (x j) (hx0 j))
  let φ : characterLattice C.p.toSplitPinning.torus →+ Additive Kˣ :=
    φ'.toAddMonoidHom.comp C.L.weight.symm.toLinearMap.toAddMonoidHom
  obtain ⟨t, ht⟩ := EquivariantCharacterValueDescent.exists_characterValue_eq C.p.isSplitTorus φ
  refine ⟨t, fun χ => ?_⟩
  have hl : (unitOrd (F := F)).toIntLinearMap ∘ₗ φ' =
      (Rat.castHom ℝ).toAddMonoidHom.toIntLinearMap ∘ₗ v := by
    apply b.ext
    intro j
    apply WithTop.coe_injective
    simp only [LinearMap.coe_comp, Function.comp_apply, AddMonoidHom.coe_toIntLinearMap]
    rw [coe_unitOrd, b.constr_basis]
    simpa using hxv j
  have hχ := LinearMap.congr_fun hl χ
  simp only [LinearMap.coe_comp, Function.comp_apply, AddMonoidHom.coe_toIntLinearMap] at hχ
  rw [ht (C.L.weight χ)]
  have hφ : φ (C.L.weight χ) = φ' χ := by
    simp [φ]
  refine (congrArg (fun u : Additive Kˣ => ord (u.toMul : K)) hφ).trans ?_
  rw [← coe_unitOrd, hχ]
  rfl

/-- A torus point whose character values have valuations `v` carries the split bounds at `v`
onto the bounds of the same depth at the origin. -/
theorem Chart.splitBound_point_iff {v : ToralPoint D ℚ}
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : ∀ χ : D.X, ord (Lie.characterValue (C.L.weight χ) h : K) = ((v χ : ℚ) : ℝ)) (d : ℚ)
    (X : Additive (lieKernel C.G K)) :
    C.splitBound 0 d (adjoint C.G K (C.point h) X) ↔ C.splitBound v d X := by
  obtain ⟨⟨H, z⟩, rfl⟩ := C.expand.surjective X
  simp only [C.adjoint_point_expand, Chart.splitBound, LinearEquiv.symm_apply_apply]
  refine and_congr Iff.rfl (forall_congr' fun a => ?_)
  have hd : rootDepth (0 : ToralPoint D ℚ) d a = rootDepth v d a + v (D.datum.root a) := by
    simp [rootDepth]
  rw [AddValuation.map_mul, hh, add_comm _ (ord (z a)), hd, Rat.cast_add, WithTop.coe_add]
  exact WithTop.add_le_add_iff_right WithTop.coe_ne_top

/-- Torus points fix the toral vectors of the chart. -/
theorem Chart.adjoint_point_toral (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (H : ToralPoint D K) :
    adjoint C.G K (C.point h) (C.expand (H, 0)) = C.expand (H, 0) := by
  rw [C.adjoint_point_expand]
  congr 2
  funext a
  rw [Pi.zero_apply, mul_zero]

/-- Conjugating by a torus point whose character values have valuations `v` carries the
stabilizer of the bounds at the origin into the stabilizer of the bounds at `v`. -/
theorem Chart.conj_mem_splitStabilizer {v : ToralPoint D ℚ}
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : ∀ χ : D.X, ord (Lie.characterValue (C.L.weight χ) h : K) = ((v χ : ℚ) : ℝ))
    {s : GeometricLie.Points K C.G} (hs : s ∈ C.splitStabilizer 0) :
    (C.point h)⁻¹ * s * C.point h ∈ C.splitStabilizer v := by
  intro d X
  rw [← C.splitBound_point_iff hh, ← C.splitBound_point_iff hh d X]
  have e : adjoint C.G K (C.point h) (adjoint C.G K ((C.point h)⁻¹ * s * C.point h) X) =
      adjoint C.G K s (adjoint C.G K (C.point h) X) := by
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2
    group
  rw [e]
  exact hs d _

/-- Multiplying by a scalar of valuation `e` raises every split bound by `e`. -/
theorem Chart.splitBound_smul_iff {v : ToralPoint D ℚ} {d e : ℚ} {c : K}
    (hc : ord c = ((e : ℝ) : WithTop ℝ)) (X : Additive (lieKernel C.G K)) :
    C.splitBound v (d + e) (c • X) ↔ C.splitBound v d X := by
  have key (r : ℚ) (y : K) :
      (((r + e : ℚ) : ℝ) : WithTop ℝ) ≤ ord (c * y) ↔ ((r : ℝ) : WithTop ℝ) ≤ ord y := by
    rw [AddValuation.map_mul, hc, Rat.cast_add, WithTop.coe_add, add_comm ((r : ℝ) : WithTop ℝ)]
    exact WithTop.add_le_add_iff_left WithTop.coe_ne_top
  have hd (a : R) : rootDepth v (d + e) a = rootDepth v d a + e := by
    simp only [rootDepth]
    ring
  simp only [Chart.splitBound, map_smul, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul, hd, key]

/-- A vector fixed after scaling by a nonzero scalar is fixed. -/
theorem Chart.adjoint_eq_of_smul {c : K} (hc : c ≠ 0) {h : GeometricLie.Points K C.G}
    {X : Additive (lieKernel C.G K)} (hX : adjoint C.G K h (c • X) = c • X) :
    adjoint C.G K h X = X := by
  have e := congrArg (fun Y => c⁻¹ • Y) hX
  simp only [LinearMap.map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at e
  exact e

/-- Conjugating a centralizing element of a toral vector by a torus point keeps it
centralizing. -/
theorem Chart.adjoint_conj_point_toral (t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    {h : GeometricLie.Points K C.G} {H : ToralPoint D K}
    (hH : adjoint C.G K h (C.expand (H, 0)) = C.expand (H, 0)) :
    adjoint C.G K ((C.point t)⁻¹ * h * C.point t) (C.expand (H, 0)) = C.expand (H, 0) := by
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, C.adjoint_point_toral, hH]
  conv_lhs => rw [← C.adjoint_point_toral t H]
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- The support property for a pair of vectors at the origin and depth zero. -/
def Chart.OriginSupport (z x : Additive (lieKernel C.G K)) : Prop :=
  ∀ g : GeometricLie.Points K C.G, C.splitBound 0 0 (adjoint C.G K g⁻¹ x) →
    ∃ h : GeometricLie.Points K C.G, adjoint C.G K h z = z ∧ h⁻¹ * g ∈ C.splitStabilizer 0

/-- The support property at any position and depth follows from the support property at the
origin and depth zero of the toral vectors scaled to depth zero. -/
theorem Chart.support_of_originSupport {H H' : ToralPoint D K} {d : ℚ} {c : K}
    (hc : ord c = ((-d : ℚ) : ℝ))
    (hs : C.OriginSupport (c • C.expand (H, 0)) (c • C.expand (H', 0)))
    (v : ToralPoint D ℚ) (g : GeometricLie.Points K C.G)
    (hg : C.splitBound v d (adjoint C.G K g⁻¹ (C.expand (H', 0)))) :
    ∃ h : GeometricLie.Points K C.G, adjoint C.G K h (C.expand (H, 0)) = C.expand (H, 0) ∧
      h⁻¹ * g ∈ C.splitStabilizer v := by
  obtain ⟨t, ht⟩ := C.exists_shift_point v
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hc
    exact WithTop.top_ne_coe hc
  obtain ⟨T, hT⟩ : ∃ T, T = C.point t := ⟨_, rfl⟩
  have hfixT (H₀ : ToralPoint D K) : adjoint C.G K T (C.expand (H₀, 0)) = C.expand (H₀, 0) := by
    rw [hT]
    exact C.adjoint_point_toral t H₀
  have hfix (H₀ : ToralPoint D K) : adjoint C.G K T⁻¹ (C.expand (H₀, 0)) = C.expand (H₀, 0) := by
    conv_lhs => rw [← hfixT H₀]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hg' : C.splitBound 0 0 (adjoint C.G K (T * g * T⁻¹)⁻¹ (c • C.expand (H', 0))) := by
    have e0 : adjoint C.G K (T * g * T⁻¹)⁻¹ (C.expand (H', 0)) =
        adjoint C.G K T (adjoint C.G K g⁻¹ (C.expand (H', 0))) := by
      have e1 : (T * g * T⁻¹)⁻¹ = T * (g⁻¹ * T⁻¹) := by group
      rw [e1, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
      exact congrArg (fun Y => adjoint C.G K T (adjoint C.G K g⁻¹ Y)) (hfix H')
    rw [LinearMap.map_smul, e0]
    have hb := (C.splitBound_point_iff ht d (adjoint C.G K g⁻¹ (C.expand (H', 0)))).2 hg
    rw [← hT] at hb
    have := (C.splitBound_smul_iff (v := 0) (d := d) hc _).2 hb
    rwa [add_neg_cancel] at this
  obtain ⟨h', hz, hm⟩ := hs _ hg'
  refine ⟨T⁻¹ * h' * T, ?_, ?_⟩
  · rw [hT]
    exact C.adjoint_conj_point_toral t (C.adjoint_eq_of_smul hc0 hz)
  · have e : (T⁻¹ * h' * T)⁻¹ * g = T⁻¹ * (h'⁻¹ * (T * g * T⁻¹)) * T := by group
    rw [e, hT]
    rw [hT] at hm
    exact C.conj_mem_splitStabilizer ht hm

/-- Lower bounds for the graded valuation of the tame field are lower bounds for the valuation
of the separable closure. -/
theorem TameGrading.le_ord_iff (x : B.tameField) (r : ℚ) :
    ((r : ℝ) : WithTop ℝ) ≤ ord (x : K) ↔ (r : WithTop ℚ) ≤ P.graded.val x := by
  rw [← P.val_eq]
  cases h : P.graded.val x with
  | top => simp
  | coe q => simp

theorem TameGrading.lt_ord_iff (x : B.tameField) (r : ℚ) :
    ((r : ℝ) : WithTop ℝ) < ord (x : K) ↔ (r : WithTop ℚ) < P.graded.val x := by
  rw [← P.val_eq]
  cases h : P.graded.val x with
  | top => simp
  | coe q => simp

theorem geometricPoint_eval (X : ToralPoint D B.tameField) (χ : D.X) :
    B.geometricPoint X χ = (X χ : K) := rfl

/-- The leading part of a leading pair, scaled by a scalar of valuation `-d`, is integral,
the scaled deeper part has positive valuation, and the values of the scaled leading part on the
roots of the chart vanish exactly where the leading vector vanishes and are units otherwise. -/
theorem leading_scaled {Z₀ X₀ : ToralPoint D B.tameField} {d : ℚ}
    {Z : ToralPoint D (AlgebraicClosure k)} (hL : LeadingPair P.graded R Z₀ X₀ d Z) {c : K}
    (hc : ord c = ((-d : ℚ) : ℝ)) :
    (∀ χ, 0 ≤ ord ((c • B.geometricPoint Z₀) χ)) ∧
      (∀ χ, 0 < ord ((c • B.geometricPoint X₀) χ)) ∧
      (∀ a : R, (c • B.geometricPoint Z₀) (D.datum.root a) = 0 ↔ Z (D.datum.root a) = 0) ∧
      ∀ a : R, (c • B.geometricPoint Z₀) (D.datum.root a) ≠ 0 →
        ord ((c • B.geometricPoint Z₀) (D.datum.root a)) = 0 := by
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, AddValuation.map_zero] at hc
    exact WithTop.top_ne_coe hc
  have hd : (((-d : ℚ) : ℝ) : WithTop ℝ) + ((d : ℝ) : WithTop ℝ) = 0 := by
    rw [← WithTop.coe_add, ← WithTop.coe_zero]
    congr 1
    push_cast
    ring
  have hzero (a : R) : (c • B.geometricPoint Z₀) (D.datum.root a) = 0 ↔
      Z (D.datum.root a) = 0 := by
    rw [LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc0, geometricPoint_eval,
      ZeroMemClass.coe_eq_zero, hL.central a.val a.property]
    exact ⟨fun h => h.2, fun h => ⟨a.property, h⟩⟩
  refine ⟨fun χ => ?_, fun χ => ?_, hzero, fun a ha => ?_⟩
  · obtain ⟨hm, -⟩ := hL.leading.2 χ
    rw [P.graded.mem_piece, ← TameGrading.le_ord_iff] at hm
    rw [LinearMap.smul_apply, smul_eq_mul, geometricPoint_eval, AddValuation.map_mul, hc, ← hd]
    exact add_le_add (le_refl _) hm
  · have hm := hL.deeper χ
    rw [← TameGrading.lt_ord_iff] at hm
    rw [LinearMap.smul_apply, smul_eq_mul, geometricPoint_eval, AddValuation.map_mul, hc, ← hd]
    exact WithTop.add_lt_add_left WithTop.coe_ne_top hm
  · have hZ : Z (D.datum.root a) ≠ 0 := fun h => ha ((hzero a).2 h)
    obtain ⟨hm, hr⟩ := hL.leading.2 (D.datum.root a)
    have hle := (P.graded.mem_piece _ _).1 hm
    have hnlt : ¬ (d : WithTop ℚ) < P.graded.val (Z₀ (D.datum.root a)) := by
      rw [← P.graded.ker_reduce d ⟨_, hm⟩, hr]
      exact hZ
    have heq : P.graded.val (Z₀ (D.datum.root a)) = d := (eq_of_le_of_not_lt hle hnlt).symm
    have hord : ord ((Z₀ (D.datum.root a) : B.tameField) : K) = ((d : ℝ) : WithTop ℝ) := by
      rw [← P.val_eq, heq]
      rfl
    rw [LinearMap.smul_apply, smul_eq_mul, geometricPoint_eval, AddValuation.map_mul, hc, hord,
      hd]

/-- The support property at the origin and depth zero for toral sums `H + H'` whose leading
part `H` is integral with root values zero or units, whose deeper part `H'` has positive
valuation, and whose leading part vanishes on the roots of the chart exactly where an integral
linear form `θ₀` on the characters vanishes. -/
def Chart.OriginCore : Prop :=
  ∀ (H H' : ToralPoint D K) (θ₀ : D.X →ₗ[ℤ] ℤ),
    (∀ χ, 0 ≤ ord (H χ)) → (∀ χ, 0 < ord (H' χ)) →
    (∀ a : R, H (D.datum.root a) ≠ 0 → ord (H (D.datum.root a)) = 0) →
    (∀ a : R, θ₀ (D.datum.root a) = 0 ↔ H (D.datum.root a) = 0) →
    C.OriginSupport (C.expand (H, 0)) (C.expand (H + H', 0))

/-- The character and cocharacter lattices of the torus of the chart are free of finite rank. -/
theorem Chart.lattices :
    (Module.Free ℤ (characterLattice C.p.toSplitPinning.torus) ∧
      Module.Finite ℤ (characterLattice C.p.toSplitPinning.torus)) ∧
    (Module.Free ℤ (cocharacterLattice C.p.toSplitPinning.torus) ∧
      Module.Finite ℤ (cocharacterLattice C.p.toSplitPinning.torus)) := by
  obtain ⟨J, _, ⟨e⟩⟩ := C.p.toSplitPinning.isSplitTorus
  let f : C.p.toSplitPinning.torus ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of K)) J :=
    CommGroupScheme.isoOfGroupIso e
  let x : characterLattice C.p.toSplitPinning.torus ≃ₗ[ℤ] (J → ℤ) :=
    ((characterLattice.congr f).trans (splitTorus.characterLatticeEquiv K J)).toIntLinearEquiv
  let y : cocharacterLattice C.p.toSplitPinning.torus ≃ₗ[ℤ] (J → ℤ) :=
    ((cocharacterLattice.congr f).trans (splitTorus.cocharacterLatticeEquiv K J)).toIntLinearEquiv
  exact ⟨⟨Module.Free.of_equiv x.symm, Module.Finite.equiv x.symm⟩,
    ⟨Module.Free.of_equiv y.symm, Module.Finite.equiv y.symm⟩⟩

/-- The support property of a leading pair at every position and depth follows from the
support property at the origin. -/
theorem Chart.leadingAbsolute_of_originCore (hcore : C.OriginCore)
    (hu : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : k))
    {Z₀ X₀ : ToralPoint D B.tameField} {d : ℚ} {Z : ToralPoint D (AlgebraicClosure k)}
    (hL : LeadingPair P.graded R Z₀ X₀ d Z) (v : ToralPoint D ℚ) (g : GeometricLie.Points K C.G)
    (hg : C.splitBound v d (adjoint C.G K g⁻¹ (C.expand (B.geometricPoint (Z₀ + X₀), 0)))) :
    ∃ h : GeometricLie.Points K C.G,
      adjoint C.G K h (C.expand (B.geometricPoint Z₀, 0)) = C.expand (B.geometricPoint Z₀, 0) ∧
        h⁻¹ * g ∈ C.splitStabilizer v := by
  obtain ⟨c, -, hc⟩ := LocalField.exists_ord_eq_rat (F := F) (-d)
  obtain ⟨h1, h2, h3, h4⟩ := leading_scaled hL hc
  have hu' : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : AlgebraicClosure k) := by
    have := hu.map (algebraMap k (AlgebraicClosure k))
    simpa using this
  obtain ⟨⟨_, _⟩, _, _⟩ := C.lattices
  have := C.p.toSplitPinning.isReduced
  obtain ⟨ν, hν, -⟩ := toralLeviDirection C.p.toSplitPinning.rootDatum hu'
    (Z ∘ₗ C.L.weight.symm.toLinearMap)
  refine C.support_of_originSupport hc ?_ v g hg
  have e1 : c • C.expand (B.geometricPoint Z₀, 0) = C.expand (c • B.geometricPoint Z₀, 0) := by
    rw [← LinearEquiv.map_smul, Prod.smul_mk, smul_zero]
  have e2 : c • C.expand (B.geometricPoint (Z₀ + X₀), 0) =
      C.expand (c • B.geometricPoint Z₀ + c • B.geometricPoint X₀, 0) := by
    rw [← LinearEquiv.map_smul, Prod.smul_mk, smul_zero, ← smul_add]
    congr 3
  rw [e1, e2]
  refine hcore _ _ ((C.p.toSplitPinning.rootDatum.toLinearMap.flip ν).comp
    C.L.weight.toLinearMap) h1 h2 h4 fun a => ?_
  obtain ⟨i, rfl⟩ := C.L.index.surjective a
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearMap.flip_apply]
  rw [C.L.root i, hν i]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [← C.L.root i, LinearEquiv.symm_apply_apply]
  exact (h3 (C.L.index i)).symm

end Langlands.Endoscopy.Weighted.Facet
