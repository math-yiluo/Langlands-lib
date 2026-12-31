import Langlands.Endoscopy.Weighted.ReferenceInertiaSigns
import Langlands.Endoscopy.Weighted.ReferencePeriodWeights
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-! # Inertia on the adjoint logarithmic periods from geometric torsion -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Endoscopy.Weighted.WeylCup
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois.Separable
open Principal groupCohomology IsWeilProjection AbsoluteTorus TorusLogarithm Multiplicative
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

section Torsion
open LocalGalois IsLocalRing
private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F
local instance : Finite (ResidueField (baseIntegers F)) := localResidue_finite F

omit [CharZero F] in
/-- Orders of roots of unity fixed by inertia are unbounded. -/
private theorem large_order (σ : Gal(Ω/F)) (hσ : σ ∈ separableInertia F) (k : ℕ) :
    ∃ m : ℕ, k < m ∧ (∀ x : Ω, x ^ m = 1 → σ x = x) := by
  let q := Nat.card (ResidueField (baseIntegers F))
  have hq : 1 < q := Finite.one_lt_card
  refine ⟨q ^ (k+1) - 1,?_,?_⟩
  · have hn : k+1 < q ^ (k+1) := Nat.lt_pow_self hq
    omega
  · intro x hx
    let a : sepClosureIntegers F := ⟨x,mem_integers_of_pow_eq_one F (teichOrder_ne_zero F
      (Nat.succ_pos k)) hx⟩
    exact (mem_inertiaFixedField_iff F x).mp (LocalGalois.Separable.mem_inertiaFixedField_of_pow_eq_one F
      (Nat.succ_pos k) a (Subtype.ext hx)) σ hσ

end Torsion

variable {T : Type} [CommGroup T] {w : T →* ℂˣ}
  {χ : w.ker →* (SeparableClosure F)ˣ →* (SeparableClosure F)ˣ}

/-- Testing normalized periods on torsion of orders with trivial inertia detects equality. -/
theorem PhaseCoordinates.detect (c : PhaseCoordinates w) (hc : χ c.period = MonoidHom.id Ωˣ)
    (σ : Gal(Ω/F)) (hσ : σ ∈ separableInertia F) (v v' : w.ker)
    (h : ∀ m : ℕ, (∀ x : Ω, x ^ m = 1 → σ x = x) → ∀ z : Ωˣ, z ^ m = 1 → χ v z = χ v' z) :
    v = v' := by
  let u := v / v'
  obtain ⟨k,hk⟩ := c.logs.integral _ u.property
  have hu : u = c.period ^ k := by
    apply Subtype.ext
    apply c.coord.injective
    apply toAdd.injective
    rw [c.period_power]
    exact hk
  obtain ⟨m,hm,hfix⟩ := large_order σ hσ k.natAbs
  have hn : m ≠ 0 := by omega
  let : NeZero (m : Ω) := ⟨by exact_mod_cast hn⟩
  obtain ⟨ξ,hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω m
  let z := (hξ.isUnit hn).unit
  have hz : IsPrimitiveRoot z m := by
    rw [← IsPrimitiveRoot.coe_units_iff]
    simpa only [z,IsUnit.unit_spec] using hξ
  have he : χ u z = 1 := by
    rw [show u = v / v' from rfl,map_div,MonoidHom.div_apply,h m hfix z hz.pow_eq_one,div_self']
  rw [hu,map_zpow,hc,MonoidHom.zpow_apply,MonoidHom.id_apply] at he
  have hd := Int.natAbs_dvd_natAbs.mpr ((hz.zpow_eq_one_iff_dvd k).mp he)
  rw [Int.natAbs_natCast] at hd
  have h0 : k = 0 := by
    by_contra hk'
    exact (not_le.mpr hm) (Nat.le_of_dvd (Int.natAbs_pos.mpr hk') hd)
  apply div_eq_one.mp
  exact hu.trans (by rw [h0,zpow_zero])

namespace WordPair.IntegralChart
open EquivariantCharacterValueDescent
open private Langlands.Endoscopy.Weighted.WeylCup.WordPair.IntegralChart.fixed_character from
  Langlands.Endoscopy.Weighted.ReferenceInertiaSigns

omit [CharZero F] in
private theorem torsion {S : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus S.toGrp) (hS : IsSplitTorus (baseChanged F (inertiaFixedField F) S.toGrp))
    (σ : Gal(Ω/F)) (hσ : σ ∈ separableInertia F) (m : ℕ) (hm : ∀ x : Ω, x ^ m = 1 → σ x = x)
    (x : affinePoints S.toGrp 𝔸) (hx : x ^ m = 1) : σ • x = x := by
  have hs := GaloisPinningData.isSplitTorus_separableClosure S hT
  let e := Lie.affineBaseChangeEquiv F Ω S.toGrp Ω
  obtain ⟨y,rfl⟩ := e.surjective x
  have hy : y ^ m = 1 := e.injective (by rw [map_pow,map_one,hx])
  have he : inverseConjugate F Ω S σ y = y := by
    apply eq_of_characterValue_eq (k := F) (L := Ω) (T := S) hs
    intro χ
    have hc := Langlands.Endoscopy.Weighted.WeylCup.WordPair.IntegralChart.fixed_character
      (S := S) hS σ hσ χ
    apply Units.ext
    rw [characterValue_inverseConjugate,hc]
    let f := MonoidHom.mk' (Lie.characterValue (A := Ω) χ) (CocharacterDatum.characterValue_mul χ)
    have hv : (Lie.characterValue χ y : Ω) ^ m = 1 := by
      change (f y : Ω) ^ m = 1
      rw [← Units.val_pow_eq_pow_val,← map_pow,hy,map_one,Units.val_one]
    exact σ.symm_apply_eq.mpr (hm _ hv).symm
  have hh : σ⁻¹ • e y = e y := (affineBaseChangeEquiv_inverseConjugate F Ω S σ y).symm.trans
    (congrArg e he)
  exact ((inv_smul_eq_iff).mp hh).symm

omit [CharZero F] in
/-- The pinned torus transports the scalar fixed-point test to geometric torsion. -/
theorem ExtendsTorus.fixed_torsion {H : GroupScheme (Spec (CommRingCat.of F))}
    {L : IntegralModel ↥𝒪[F] F H} {U : Subgroup (H.affinePoints 𝔸)} (h : ExtendsTorus L U)
    (σ : Gal(Ω/F)) (hσ : σ ∈ separableInertia F) (m : ℕ) (hm : ∀ x : Ω, x ^ m = 1 → σ x = x)
    {x : H.affinePoints 𝔸} (hu : x ∈ U) (hx : x ^ m = 1) : σ • x = x := by
  obtain ⟨S,t,N,ht,hn,_,rfl⟩ := h
  obtain ⟨y,rfl⟩ := hu
  have : IsClosedImmersion t.hom.hom.left := ht.2.1
  have : Mono t.hom.hom := Over.mono_of_mono_left _
  have hy : y ^ m = 1 := by
    apply (cancel_mono t.hom.hom).mp
    change affinePointsTarget S.toGrp t 𝔸 (y ^ m) = affinePointsTarget S.toGrp t 𝔸 1
    rw [map_pow,map_one,hx]
  have hf := torsion ht.1 (DiagramFixedSubtorusProof.split_unramified N hn) σ hσ m hm y hy
  have hg : affinePointsTarget S.toGrp t 𝔸 (σ • y) = σ • affinePointsTarget S.toGrp t 𝔸 y := by
    change (_ ≫ y) ≫ t.hom.hom = _ ≫ y ≫ t.hom.hom
    rw [Category.assoc]
  rw [← hg,hf]

variable {I M N : Type} [AddCommGroup M] [AddCommGroup N]
  {Q : RootDatum I M N} {W : Type} [Group W] [MulDistribMulAction W (SeparableClosure F)ˣ]
  {ι₀ : H2 (Rep.ofMulDistribMulAction W (SeparableClosure F)ˣ) →+ Additive ℂˣ}
  {P : WordPair.{0,0,0,0,0,0,0,0,0,0} W (SeparableClosure F)ˣ ι₀}
  {p : W →* Gal(SeparableClosure F/F)} {C : PeriodChart Q P.E χ} {b : Q.Base}
  {A : IntegralChart C b} (B : A.Model p) (c : PhaseCoordinates w)
  (hc : χ c.period = MonoidHom.id (SeparableClosure F)ˣ)
  (ha : ∀ (g : W) (a : (SeparableClosure F)ˣ), Units.map (p g).toMonoidHom a = g • a)
  {i : W} (hi : p i ∈ separableInertia F) (hg : P.geom.n i = 1)

namespace Model
include B c hc ha hi hg

/-- The geometric model and period pairing force trivial inertia on the
adjoint period lattice, without equivariance of a dual torus cover. -/
theorem fixed_period (v : P.p.f₁.ker) : P.L.act₁ i v.val = v.val := by
  apply simple_ext (Q := Q.flip) b C.logs
  intro j
  refine congrArg Subtype.val (c.detect hc (p i) hi (C.ex.rootPeriod j.val (act₁ P.p i v))
    (C.ex.rootPeriod j.val v) ?_)
  intro m hm z hz
  have hu : B.e (P.geom.j (C.geo.coroot j.val z)) ∈ (B.e.toMonoidHom.comp P.geom.j).range := ⟨_,rfl⟩
  have hx := B.pinned.fixed_torsion (p i) hi m hm hu (by
    rw [← map_pow,← map_pow,← map_pow,hz,map_one,map_one,map_one])
  rw [← B.action] at hx
  have ht : P.X.act₀ i (C.geo.coroot j.val z) = C.geo.coroot j.val z := by
    apply P.geom.inj
    rw [P.geom.action,hg,inv_one,one_mul,mul_one]
    exact B.e.injective hx
  have he := P.E.eq_left i v (C.geo.coroot j.val z)
  rw [ht,C.ev.left,C.ev.left,← ha] at he
  refine he.trans ?_
  apply Units.ext
  apply hm
  rw [← Units.val_pow_eq_pow_val,← map_pow,hz,map_one,Units.val_one]

/-- Every lift of the fixed adjoint point is itself fixed. The orbit of
the lift is finite, whereas translation by a nonzero period has infinite order. -/
theorem fixed_log (r : LocalLogs p P.X P.p P.x P.z) (hz : P.z.1 i = 1)
    (s : P.B) (hs : P.p.f₁ s = P.z.2) : P.L.act₁ i s = s := by
  have he : P.p.f₁ (P.L.act₁ i s / s) = 1 := by
    rw [map_div,P.p.eq₁,hs,div_eq_one]
    have h := P.hz.2.2 i
    rw [hz,map_one] at h
    exact (inv_mul_eq_one.mp (show P.z.2⁻¹ * P.Y.act₁ i P.z.2 = 1 by
      simpa [eq_comm] using h)).symm
  let a : P.p.f₁.ker := ⟨_,he⟩
  have hv := B.fixed_period c hc ha hi hg a
  have hstep : P.L.act₁ i s = a.val * s := (div_mul_cancel _ _).symm
  have hp (n : ℕ) : P.L.act₁ (i ^ n) s = a.val ^ n * s := by
    induction n with
    | zero => rw [pow_zero,pow_zero,map_one,MulAut.one_apply,one_mul]
    | succ n ih =>
      rw [pow_succ',map_mul,MulAut.mul_apply,ih,map_mul,map_pow,hv,hstep,← mul_assoc,pow_succ]
  obtain ⟨f,hf,hf'⟩ := r.log₁ s
  let : Finite (Set.range f) := hf.range_finite.to_subtype
  obtain ⟨n,m,hnm,h⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ =>
    (⟨f (p (i ^ n)),_,rfl⟩ : Set.range f))
  have h' : f (p (i ^ n)) = f (p (i ^ m)) := congrArg Subtype.val h
  simp only [hf',MonoidHom.id_apply,hp,mul_left_inj] at h'
  have hv' : a.val = 1 := by
    apply simple_ext (Q := Q.flip) b C.logs
    intro j
    apply c.logs.injective ((n : ℤ) - m) (by omega)
    change (C.logs.root j.val a.val) ^ ((n : ℤ) - m) = (C.logs.root j.val 1) ^ ((n : ℤ) - m)
    rw [map_one,one_zpow,zpow_sub,zpow_natCast,zpow_natCast,← map_pow,← map_pow,h',mul_inv_cancel]
  rw [hstep,hv',one_mul]

end Model
end WordPair.IntegralChart

namespace WordPair
omit [CharZero F]
variable {W : Type} [Group W] [MulDistribMulAction W (SeparableClosure F)ˣ]
  {ι₀ : H2 (Rep.ofMulDistribMulAction W (SeparableClosure F)ˣ) →+ Additive ℂˣ}
  {p : W →* Gal(SeparableClosure F/F)} (d : IsWeilProjection p)
  (P : WordPair W (SeparableClosure F)ˣ ι₀)

/-- Inertia conditions only on the cochains and the logarithms actually
used to form their cup. -/
structure FixedLogs : Prop where
  geometric : ∀ i, d.degree i = 1 → P.x.1 i = 1
  dual : ∀ i, d.degree i = 1 → P.z.1 i = 1
  first : ∀ i, d.degree i = 1 → ∀ g, P.L.act₀ i (P.normalizedLog.l g) = P.normalizedLog.l g
  second : ∀ i, d.degree i = 1 → P.L.act₁ i P.normalizedLog.s = P.normalizedLog.s

namespace FixedLogs
variable {d P} (u : P.FixedLogs d) {i : W} (hi : d.degree i = 1)
include u hi

private theorem one : P.normalizedLog.l i = 1 := by
  simp only [normalizedLog,ite_eq_left (u.dual i hi)]

private theorem right_log (g : W) : P.normalizedLog.l (g * i) = P.normalizedLog.l g := by
  have h : P.z.1 (g * i) = P.z.1 g := by rw [P.hz.2.1,u.dual i hi,map_one,mul_one]
  simp only [normalizedLog,h]

theorem left (g : W) : (P.E.boundary P.normalizedLog P.hz).cup P.x (i,g) = 1 := by
  have hk : d.degree (g⁻¹ * i * g) = 1 := by rw [map_mul,map_mul,map_inv,hi,mul_one,inv_mul_cancel]
  have hl : P.normalizedLog.l (i * g) = P.normalizedLog.l g := by
    simpa only [← mul_assoc,mul_inv_cancel,one_mul] using u.right_log hk g
  have hb : P.normalizedLog.b P.hz i = 1 := by
    apply Subtype.ext
    simp only [TorusLogarithm.b,u.second i hi,u.one hi,map_one,div_self',OneMemClass.coe_one]
  have hc : P.normalizedLog.c P.hz i g = 1 := by
    apply Subtype.ext
    simp only [TorusLogarithm.c,u.first i hi,u.one hi,hl,one_mul,div_self',OneMemClass.coe_one]
  change P.E.left _ (P.X.act₀ i (P.x.1 g)) * P.E.right _ (P.X.act₁ (i * g) P.x.2) = 1
  rw [hb,hc,map_one,map_one,MonoidHom.one_apply,MonoidHom.one_apply,one_mul]

theorem right (g : W) : (P.E.boundary P.normalizedLog P.hz).cup P.x (g,i) = 1 := by
  have hc : P.normalizedLog.c P.hz g i = 1 := by
    apply Subtype.ext
    simp only [TorusLogarithm.c,u.one hi,u.right_log hi,map_one,mul_one,div_self',OneMemClass.coe_one]
  change P.E.left _ (P.X.act₀ g (P.x.1 i)) * P.E.right _ (P.X.act₁ (g * i) P.x.2) = 1
  rw [hc,u.geometric i hi,map_one,map_one,map_one,MonoidHom.one_apply,one_mul]

omit hi in
theorem continuous_zero
    (ha : ∀ (g : W) (a : Ωˣ), Units.map (p g).toMonoidHom a = g • a)
    (r : LocalLogs p P.X P.p P.x P.z) (hu : P.IntegralAt d.φ) : P.continuousValue d ha r = 0 := by
  let D := P.E.boundary P.normalizedLog P.hz
  have he := P.extends_cup r
  have h := LocalLogs.of_log d.dense ha r P.hx P.hz P.E P.h₀ P.h₁ P.normalizedLog
    (P.extends_normalized r) he (D.cup_cycle P.hx) rfl
  apply h.symm.trans
  exact d.unitClass_zero ha (D.cup_cycle P.hx) he (fun _ => u.left) (fun _ => u.right)
    (fun j => P.integral_cup ha P.normalizedLog (d.φ ^ j) d.φ hu)

end FixedLogs

theorem shift_scalar_of_fixed
    (ha : ∀ (g : W) (a : Ωˣ), Units.map (p g).toMonoidHom a = g • a)
    (r : LocalLogs p P.X P.p P.x P.z) (a : P.U) (h : P.X.regular (P.x * P.X.boundary a).1)
    (u : (P.translate a h).FixedLogs d) (hu : (P.translate a h).IntegralAt d.φ) :
    P.arithmeticScalar d ha r = 1 := by
  rw [P.arithmeticScalar_eq_one]
  have r' : LocalLogs p P.X P.p (P.x * P.X.boundary a) P.z :=
    { r with first := r.first.comp₂ (r.geo₀ a) (fun v w => v * (a⁻¹ * w)) }
  exact (LocalLogs.geometric_boundary d.dense ha r P.hx P.hz P.E P.h₀ P.h₁ a
    (P.translate a h).hx r').symm.trans (u.continuous_zero ha r' hu)

end WordPair
end Langlands.Endoscopy.Weighted.WeylCup
