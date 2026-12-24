import Langlands.Endoscopy.Weighted.PinnedPosition
import Langlands.Endoscopy.Weighted.DiagramPinnedOrigin
import Langlands.Endoscopy.Weighted.CorootCorrectionProof
import Langlands.Endoscopy.Weighted.LeviCoverIndexProof

/-! # The same Levi power in the finite and geometric charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry SemidirectProduct
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.PinnedField
open GroupScheme GaloisPointComparison LocalGalois.Separable CharZeroLocalField

universe u v w

attribute [local instance] twistedLeviTopology
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

section FiniteChart
variable {m : M ⟶ G} {T : TwistedLeviModel B U m} (L : PinnedField T)

/-- The geometric point corresponding to the finite chart coordinate. -/
def geometric : rationalPoints (baseChanged F L.E G) →* G.affinePoints 𝔸 :=
  (G.affinePointMap (CommAlgCat.ofHom L.E.val)).comp (baseChangeCoeffEquiv F L.E G).toMonoidHom

theorem geometric_extend (x : rationalPoints G) :
    L.geometric (rationalExtend F L.E G x) = twistRationalMap F G x := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  rw [geometric, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, baseChangeCoeffEquiv_rationalExtend]
  exact GaloisPoint.relativeExtend_extend F L.E Ω G _

theorem geometric_correction :
    L.geometric L.t = G.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)
      (baseChangeCoeffEquiv F (inertiaFixedField F) G
        (rationalPoints.map T.pinning.pin.inclusion T.pinning.t)) := by
  rw [← L.extendsPoint, ← MonoidHom.comp_apply, ← affinePointMap_comp]
  rfl

theorem geometric_action (x : rationalPoints (baseChanged F L.E G)) :
    L.geometric (chartAction L.E T.pinning.θ (chartGenerator T.pinning.θ) x) =
      G.affinePointsTarget T.pinning.θ.asIso.hom 𝔸 (L.geometric x) := by
  change G.affinePointMap _ (baseChangeCoeffEquiv F L.E G
    (rationalPoints.map ((GroupScheme.baseChange (baseMap F L.E)).map T.pinning.θ.asIso.hom) x)) = _
  rw [baseChangeCoeffEquiv_map]
  exact DFunLike.congr_fun (G.affinePointsTarget_naturality _ (CommAlgCat.ofHom L.E.val)) _

/-- The order bound from the coroot correction gives a rational Levi
power of the integral origin. -/
theorem rational_levi_power (hc : IsCorootCorrection T) :
    ∃ (n : ℕ) (_ : 0 < n) (x : rationalPoints M),
      L.chart U.origin ^ n = L.incl (rationalPoints.map m x) := by
  have : FiniteDimensional F L.E := L.finite
  have : IsGalois F L.E := L.galois
  obtain ⟨-, ⟨J, ht, hs, he⟩, hp⟩ := (finitePinnedChart T).2 L
  have h := hp _ (corootCorrection T hc)
  have hpow := (twistedPower F L.E G _ B U.origin L.t _ _ _ _ h).2.2.2
  have ho : (B.chart U.origin).symm U.origin = 1 := by
    apply (B.chart U.origin).injective
    rw [Equiv.apply_symm_apply]
    exact (B.one_left _).symm
  have hh := hpow U.origin J ht hs (by rw [ho, map_one]; exact J.one_mem)
  rw [he] at hh
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hh
  exact ⟨_, Nat.mul_pos h.component.1 h.exponent.1, x, hx.symm⟩

end FiniteChart

variable [CharZero F] {D : DiagramReference F} {Z : DiagramCentralCocycle D}
  {Y : Type w} {C : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) Y}
  (O : DiagramOrigin Z C)

private theorem origin_order : ∃ k : ℕ, 0 < k ∧ C.ad O.δ ^ k = 1 := by
  obtain ⟨k, hk, -, he⟩ := O.tame
  refine ⟨k, hk, MulEquiv.ext fun y => ?_⟩
  have hi (j : ℕ) (z : D.G.affinePoints 𝔸) :
      (C.ad O.δ ^ j) z = z ≫ (D.θ ^ j).asIso.hom.hom.hom := by
    induction j generalizing z with
    | zero => rw [pow_zero, pow_zero]; exact (Category.comp_id z).symm
    | succ j ih =>
      have hz : C.ad O.δ z = z ≫ D.θ.asIso.hom.hom.hom := DFunLike.congr_fun O.action z
      rw [pow_succ, MulAut.mul_apply, ih, hz, pow_succ, Aut.mul_asIso, Iso.trans_hom,
        Grp.comp_hom_hom, Category.assoc]
  rw [hi, he]
  exact Category.comp_id y

variable {m : D.G ⟶ G} {T : TwistedLeviModel B U m} (L : PinnedField T)
  (hθ : m ≫ T.pinning.θ.asIso.hom = D.θ.asIso.hom ≫ m)
  (hx : D.G.affinePointsTarget m (CommAlgCat.of F (SeparableClosure F)) O.x =
    (L.geometric L.t)⁻¹)

include hθ hx in
theorem left_power (n : ℕ) :
    D.G.affinePointsTarget m 𝔸 ((diagramTwistedCoordinate C O.δ (C.left O.x O.δ) ^ n).left) =
      L.geometric ((L.chart U.origin ^ n).left) := by
  let y := diagramTwistedCoordinate C O.δ (C.left O.x O.δ)
  let z := L.chart U.origin
  have hright : y.right = C.ad O.δ := by simp [y, diagramTwistedCoordinate]
  have hy : y.left = O.x := by
    have he : (C.chart O.δ).symm (C.left O.x O.δ) = O.x :=
      (C.chart O.δ).symm_apply_apply _
    simp [y, diagramTwistedCoordinate, he]
  have hz : z.left = L.t⁻¹ := by
    have ho : (B.chart U.origin).symm U.origin = 1 := by
      apply (B.chart U.origin).injective
      rw [Equiv.apply_symm_apply]
      exact (B.one_left _).symm
    change rationalExtend F L.E G ((B.chart U.origin).symm U.origin) * _ = _
    rw [ho, map_one, one_mul]
  have ha (w : D.G.affinePoints 𝔸) : D.G.affinePointsTarget m 𝔸 (C.ad O.δ w) =
      G.affinePointsTarget T.pinning.θ.asIso.hom 𝔸 (D.G.affinePointsTarget m 𝔸 w) := by
    have hw : C.ad O.δ w = w ≫ D.θ.asIso.hom.hom.hom := DFunLike.congr_fun O.action w
    simp only [hw, affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom, hθ]
  change D.G.affinePointsTarget m 𝔸 (y ^ n).left = L.geometric (z ^ n).left
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_left, mul_left, hy, hz, hright, map_mul, map_mul, hx, map_inv]
    change _ * D.G.affinePointsTarget m 𝔸 (C.ad O.δ (y ^ n).left) =
      _ * L.geometric (chartAction L.E T.pinning.θ (chartGenerator T.pinning.θ) (z ^ n).left)
    rw [ha, ih, L.geometric_action]

include hθ hx in
/-- A single positive power and a single rational Levi element work in
both overgroups. -/
theorem common_power (hc : IsCorootCorrection T) :
    ∃ (n : ℕ) (_ : 0 < n) (x : rationalPoints D.G),
      L.chart U.origin ^ n = L.incl (rationalPoints.map m x) ∧
      diagramTwistedCoordinate C O.δ (C.left O.x O.δ) ^ n = inl (twistRationalMap F D.G x) := by
  obtain ⟨n, hn, x, he⟩ := L.rational_levi_power hc
  obtain ⟨k, hk, hk'⟩ := origin_order O
  have hpow : L.chart U.origin ^ (n * k) = L.incl (rationalPoints.map m (x ^ k)) := by
    rw [pow_mul, he, map_pow, map_pow]
  refine ⟨n * k, Nat.mul_pos hn hk, x ^ k, hpow, ?_⟩
  let y := diagramTwistedCoordinate C O.δ (C.left O.x O.δ)
  have hy : (y ^ (n * k)).right = 1 := by
    change rightHom (y ^ (n * k)) = 1
    rw [map_pow, Nat.mul_comm, pow_mul]
    have hr : rightHom y = C.ad O.δ := by
      change y.right = _
      simp [y, diagramTwistedCoordinate]
    rw [hr, hk', one_pow]
  have hl := L.left_power O hθ hx (n * k)
  rw [hpow] at hl
  change D.G.affinePointsTarget m 𝔸 (y ^ (n * k)).left =
    L.geometric (rationalExtend F L.E G (rationalPoints.map m (x ^ k))) at hl
  rw [L.geometric_extend] at hl
  have : Mono m.hom.hom := T.mono_hom
  have heq : (y ^ (n * k)).left = twistRationalMap F D.G (x ^ k) :=
    (cancel_mono m.hom.hom).mp (hl.trans (LeviCoverIndexProof.pointExtend_map (K := Ω) m _))
  have eq := inl_left_mul_inr_right (y ^ (n * k))
  rw [heq, hy, map_one, mul_one] at eq
  exact eq.symm

end Langlands.Endoscopy.Weighted.PinnedField
