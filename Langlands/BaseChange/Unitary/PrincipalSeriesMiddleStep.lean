import Langlands.BaseChange.Unitary.PrincipalSeriesInertStep

/-!
# The middle reflection of a fixed factor of even size

Let `w = w̄` be a fixed index of the similitude group, so that `B_w` is an unramified quadratic
extension with conjugation `c`, and let `p` be the coordinate with `p̄ = p + 1` (the middle pair
of an even number of coordinates). The transposition `(p p̄)` at `w` is a simple reflection of
the unitary group whose root group is the line `{b ∈ B_w : c(b) = -b}` placed at the entry
`(p, p̄)`; it is a one-dimensional space over the fixed field of `c`.

The fixed field enters through a `FixedFieldParameter`: a local field `L` with an embedding
`ι : L → B_w` onto the fixed field of `c`, a continuous additive retraction `B_w → L`, and a unit
`δ` of `B_w` with `c(δ) = -δ`. The group `unitaryTwo c` of `2 × 2` matrices fixed by
`revTwist c` embeds into `G` at the coordinates `(p, p̄)` of the `w`-component
(`middleEmbedding`); the Weyl representative `s` of the transposition is the image of the Weyl
element of `GL₂`, `t ↦ Φ(!![1, ι(t) δ; 0, 1])` is a homeomorphism `L ≃ₜ U_s`, and
`x ↦ Φ(diag(ι x, ι x⁻¹))` is the coroot. For `z = χ(Φ(diag(ι ϖ_L, ι ϖ_L⁻¹)))` with `|z| < 1`
the spherical intertwining integral along `s` is `(1 - q_L⁻¹ z) / (1 - z) · φ_{K,χ}`
(`principalSeriesBorel_hasSphericalIntegral_middleStep`). This is the factor `c_α(χ)` of
Casselman, *The unramified principal series of p-adic groups I*, Compositio Math. 40 (1980), §3,
for the long root of the quasi-split unitary group in an even number of variables, whose root
group is the additive group of the fixed field.
-/

set_option autoImplicit false

open Matrix ValuativeRel

namespace Langlands.GeneralLinear

noncomputable section

section UnitaryTwo

variable {R : Type*} [CommRing R]

/-- The unitary group of the antidiagonal Hermitian form in `GL₂`: the matrices fixed by
`revTwist c`. -/
def unitaryTwo (c : R ≃+* R) : Subgroup (GL (Fin 2) R) where
  carrier := {A | revTwist c A = A}
  mul_mem' {a b} ha hb := by
    change revTwist c (a * b) = a * b
    rw [map_mul, show revTwist c a = a from ha, show revTwist c b = b from hb]
  one_mem' := map_one (revTwist c)
  inv_mem' {a} ha := by
    change revTwist c a⁻¹ = a⁻¹
    rw [map_inv, show revTwist c a = a from ha]

theorem mem_unitaryTwo (c : R ≃+* R) (A : GL (Fin 2) R) :
    A ∈ unitaryTwo c ↔ revTwist c A = A := Iff.rfl

/-- `!![1, b; 0, 1]` is unitary when `c(b) = -b`. -/
theorem upperRoot_mem_unitaryTwo (c : R ≃+* R) {b : R} (hb : c b = -b) :
    upperRoot b ∈ unitaryTwo c := by
  rw [mem_unitaryTwo]
  apply Units.ext
  ext i j
  rw [revTwist_entry, upperRoot_inv_val, upperRoot_val]
  fin_cases i <;> fin_cases j <;> simp [Fin.rev, hb]

/-- The Weyl element of `GL₂` is unitary. -/
theorem swapTwo_mem_unitaryTwo (c : R ≃+* R) : swapTwo ∈ unitaryTwo c :=
  BaseChange.Unitary.SimilitudeModel.revTwist_swapTwo c

/-- `diag(x, x⁻¹)` is unitary when `c(x) = x`. -/
theorem torusTwo_mem_unitaryTwo {K : Type*} [Field K] (c : K ≃+* K) {x : Kˣ}
    (hx : c (x : K) = x) : torusTwo x ∈ unitaryTwo c := by
  rw [mem_unitaryTwo]
  apply Units.ext
  ext i j
  rw [revTwist_entry, ← map_inv, torusTwo_val, torusTwo_val, inv_inv]
  fin_cases i <;> fin_cases j <;> simp [Fin.rev, hx]

/-- The Weyl element of `GL₂` as an element of `unitaryTwo c`. -/
def unitaryTwoSwap (c : R ≃+* R) : unitaryTwo c := ⟨swapTwo, swapTwo_mem_unitaryTwo c⟩

theorem torusTwo_mem_integralMatrices {K : Type*} [Field K] [ValuativeRel K] {x : Kˣ}
    (hx : (x : K) ∈ (valuation K).integer) (hx' : (x : K)⁻¹ ∈ (valuation K).integer) :
    torusTwo x ∈ BaseChange.Unitary.integralMatrices K 2 := by
  rw [BaseChange.Unitary.mem_integralMatrices_iff]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [torusTwo_val]
    fin_cases i <;> fin_cases j <;> simp [hx, hx']
  · rw [← map_inv, torusTwo_val, inv_inv]
    fin_cases i <;> fin_cases j <;> simp [hx, hx']

theorem lowerTwo_mem_integralMatrices {K : Type*} [Field K] [ValuativeRel K] {a : K}
    (ha : a ∈ (valuation K).integer) :
    lowerTwo a ∈ BaseChange.Unitary.integralMatrices K 2 := by
  rw [BaseChange.Unitary.mem_integralMatrices_iff]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [lowerTwo_val]
    fin_cases i <;> fin_cases j <;> simp [ha]
  · rw [lowerTwo_inv_val]
    fin_cases i <;> fin_cases j <;> simp [ha]

theorem upperRoot_mem_integralMatrices {K : Type*} [Field K] [ValuativeRel K] {a : K}
    (ha : a ∈ (valuation K).integer) :
    upperRoot a ∈ BaseChange.Unitary.integralMatrices K 2 := by
  rw [BaseChange.Unitary.mem_integralMatrices_iff]
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [upperRoot_val]
    fin_cases i <;> fin_cases j <;> simp [ha]
  · rw [upperRoot_inv_val]
    fin_cases i <;> fin_cases j <;> simp [ha]

end UnitaryTwo

end

end Langlands.GeneralLinear

namespace Langlands.BaseChange.Unitary

noncomputable section

open GeneralLinear

/-- A local field `L` parametrizing the fixed field of a conjugation `c` of `B`: an embedding
`ι : L → B` onto the fixed field, compatible with the valuation rings, a continuous additive
retraction `B → L` of `ι`, and a unit `δ` of `B` with `c(δ) = -δ`. -/
structure FixedFieldParameter (B : Type*) [Field B] [ValuativeRel B] [TopologicalSpace B]
    (c : B ≃+* B) (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L] where
  /-- The embedding of `L` onto the fixed field. -/
  embed : L →+* B
  continuous_embed : Continuous embed
  conj_embed (t : L) : c (embed t) = embed t
  /-- A continuous additive retraction of `embed`. -/
  retract : B →+ L
  continuous_retract : Continuous retract
  retract_embed (t : L) : retract (embed t) = t
  embed_retract (x : B) (hx : c x = x) : embed (retract x) = x
  embed_mem_integer (t : L) :
    embed t ∈ (valuation B).integer ↔ t ∈ (valuation L).integer
  /-- A unit `δ` with `c(δ) = -δ`. -/
  skew : B
  skew_ne_zero : skew ≠ 0
  conj_skew : c skew = -skew
  skew_mem_integer : skew ∈ (valuation B).integer
  skew_inv_mem_integer : skew⁻¹ ∈ (valuation B).integer

namespace FixedFieldParameter

variable {B : Type*} [Field B] [ValuativeRel B] [TopologicalSpace B] {c : B ≃+* B}
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] (P : FixedFieldParameter B c L)

/-- The skew element `ι(t) δ`. -/
def root (t : L) : B := P.embed t * P.skew

theorem conj_root (t : L) : c (P.root t) = -P.root t := by
  rw [root, map_mul, P.conj_embed, P.conj_skew, mul_neg]

theorem root_add (s t : L) : P.root (s + t) = P.root s + P.root t := by
  rw [root, root, root, map_add, add_mul]

theorem root_ne_zero {t : L} (ht : t ≠ 0) : P.root t ≠ 0 :=
  mul_ne_zero ((map_ne_zero P.embed).mpr ht) P.skew_ne_zero

theorem root_mul_skew_inv (t : L) : P.root t * P.skew⁻¹ = P.embed t := by
  rw [root, mul_inv_cancel_right₀ P.skew_ne_zero]

theorem root_mem_integer_iff (t : L) :
    P.root t ∈ (valuation B).integer ↔ t ∈ (valuation L).integer := by
  rw [← P.embed_mem_integer]
  constructor
  · intro h
    rw [← P.root_mul_skew_inv]
    exact Subring.mul_mem _ h P.skew_inv_mem_integer
  · intro h
    exact Subring.mul_mem _ h P.skew_mem_integer

/-- The coordinate `x ↦ r(x δ⁻¹)` of the skew line, `r` the retraction. -/
def coord (x : B) : L := P.retract (x * P.skew⁻¹)

theorem coord_root (t : L) : P.coord (P.root t) = t := by
  rw [coord, root_mul_skew_inv, retract_embed]

theorem coord_add (x y : B) : P.coord (x + y) = P.coord x + P.coord y := by
  rw [coord, coord, coord, add_mul, map_add]

theorem coord_eq_zero_iff {x : B} (hx : c x = -x) : P.coord x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hfix : c (x * P.skew⁻¹) = x * P.skew⁻¹ := by
      rw [map_mul, map_inv₀, hx, P.conj_skew, inv_neg, neg_mul_neg]
    have h1 := P.embed_retract _ hfix
    rw [show P.retract (x * P.skew⁻¹) = 0 from h, map_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right (inv_ne_zero P.skew_ne_zero)
  · rintro rfl
    rw [coord, zero_mul, map_zero]

theorem continuous_coord [IsTopologicalRing B] : Continuous P.coord :=
  P.continuous_retract.comp (continuous_id.mul continuous_const)

theorem continuous_root [IsTopologicalRing B] : Continuous P.root :=
  P.continuous_embed.mul continuous_const

/-- The root element `!![1, ι(t) δ; 0, 1]` of `unitaryTwo c`. -/
def rootElement (t : L) : unitaryTwo c := ⟨upperRoot (P.root t), upperRoot_mem_unitaryTwo c (P.conj_root t)⟩

theorem rootElement_coe (t : L) : (P.rootElement t : GL (Fin 2) B) = upperRoot (P.root t) := rfl

theorem rootElement_add (s t : L) :
    P.rootElement (s + t) = P.rootElement s * P.rootElement t :=
  Subtype.ext (by
    rw [Subgroup.coe_mul, rootElement_coe, rootElement_coe, rootElement_coe, root_add,
      upperRoot_add])

/-- The torus `x ↦ diag(ι x, ι x⁻¹)` of `unitaryTwo c`. -/
def torus : Lˣ →* unitaryTwo c :=
  (torusTwo.comp (Units.map P.embed.toMonoidHom)).codRestrict _ fun x =>
    torusTwo_mem_unitaryTwo c (P.conj_embed (x : L))

theorem torus_coe (x : Lˣ) :
    (P.torus x : GL (Fin 2) B) = torusTwo (Units.map P.embed.toMonoidHom x) := rfl

theorem torus_conj_rootElement (x : Lˣ) (t : L) :
    P.torus x * P.rootElement t * (P.torus x)⁻¹ = P.rootElement ((x : L) ^ 2 * t) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, torus_coe, rootElement_coe,
    rootElement_coe, torusTwo_conj_upperRoot]
  congr 1
  simp only [root, Units.coe_map, map_mul, map_pow]
  rw [mul_assoc]
  rfl

theorem swap_conj_torus (x : Lˣ) :
    (unitaryTwoSwap c)⁻¹ * P.torus x * unitaryTwoSwap c = (P.torus x)⁻¹ := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv, torus_coe]
  exact swapTwo_inv_conj_torusTwo _

end FixedFieldParameter

namespace SimilitudeModel

open Shimura

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The coordinates `(p, p̄)` of the middle pair, `p̄ = p + 1`. -/
abbrev middlePair {p : Fin n} (hp : p.rev.val = p.val + 1) : Fin 2 ↪ Fin n :=
  pairEmbedding p p.rev (ne_of_adjacent hp)

theorem middlePair_rev {p : Fin n} (hp : p.rev.val = p.val + 1) (a : Fin 2) :
    middlePair hp a.rev = (middlePair hp a).rev := by
  fin_cases a
  · rfl
  · exact (Fin.rev_rev p).symm

/-- The transposition `(p p̄)` commutes with the reversal of coordinates. -/
theorem swap_rev_mirror (p i : Fin n) :
    Equiv.swap p p.rev i = (Equiv.swap p p.rev i.rev).rev := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_rev] at * <;> omega

variable [LinearOrder C.unitary.W]

/-- The permutation family: `(p p̄)` at the fixed index `w`, the identity elsewhere. -/
def middlePerm (w : C.unitary.FixedIndex) (p : Fin n) : C.unitary.W → Equiv.Perm (Fin n) :=
  fun v => if v = w then Equiv.swap p p.rev else 1

theorem middlePerm_self (w : C.unitary.FixedIndex) (p : Fin n) :
    C.middlePerm w p w = Equiv.swap p p.rev := by
  simp [middlePerm]

theorem middlePerm_of_ne (w : C.unitary.FixedIndex) (p : Fin n) {v : C.unitary.W}
    (hv : v ≠ w) : C.middlePerm w p v = 1 := by
  simp [middlePerm, hv]

theorem isMirrorFamily_middlePerm (w : C.unitary.FixedIndex) (p : Fin n) :
    C.IsMirrorFamily (C.middlePerm w p) := by
  intro v i
  by_cases h1 : v = w
  · subst h1
    rw [w.property, middlePerm_self]
    exact swap_rev_mirror p i
  have h2 : C.unitary.bar v ≠ w := fun h => h1 (by
    rw [← C.unitary.bar_involutive v, h, w.property])
  rw [middlePerm_of_ne _ w p h1, middlePerm_of_ne _ w p h2]
  simp

section Embedding

variable (w : C.unitary.FixedIndex) {p : Fin n} (hp : p.rev.val = p.val + 1)

/-- The homomorphism `Φ : unitaryTwo c → G` whose `w`-component is the block at `(p, p̄)`. -/
def middleEmbedding : unitaryTwo (C.unitary.fixedConj w w.property) →* C.G :=
  C.unitaryInclusion.comp (MonoidHom.codRestrict
    (MulEquiv.piUnits.symm.toMonoidHom.comp ((C.unitary.fixedPi w).comp
      ((blockEmbed (middlePair hp)).comp (unitaryTwo _).subtype)))
    C.unitary.G fun A => C.unitary.fixedPi_mem_G w
      ((C.fixedTwist_apply w _).trans
        ((revTwist_blockEmbed _ (middlePair_rev hp) _).trans
          (congrArg (blockEmbed (middlePair hp))
            (show revTwist _ (A : GL (Fin 2) (C.unitary.B w)) = A from A.property)))))

theorem toPi_middleEmbedding (A : unitaryTwo (C.unitary.fixedConj w w.property))
    (v : C.unitary.W) :
    C.toPi (C.middleEmbedding w hp A) v =
      C.unitary.fixedPi w (blockEmbed (middlePair hp) (A : GL (Fin 2) (C.unitary.B w))) v := by
  rw [middleEmbedding, MonoidHom.comp_apply, toPi_unitaryInclusion]
  simp [UnramifiedUnitaryDatum.matrixComponent]

theorem toPi_middleEmbedding_self (A : unitaryTwo (C.unitary.fixedConj w w.property)) :
    C.toPi (C.middleEmbedding w hp A) w =
      blockEmbed (middlePair hp) (A : GL (Fin 2) (C.unitary.B w)) := by
  rw [toPi_middleEmbedding]
  simp [UnramifiedUnitaryDatum.fixedPi]

theorem toPi_middleEmbedding_of_ne (A : unitaryTwo (C.unitary.fixedConj w w.property))
    {v : C.unitary.W} (hv : v ≠ w) : C.toPi (C.middleEmbedding w hp A) v = 1 := by
  rw [toPi_middleEmbedding]
  simp [UnramifiedUnitaryDatum.fixedPi, Pi.mulSingle_eq_of_ne hv]

theorem twistPi_toPi_middleEmbedding (A : unitaryTwo (C.unitary.fixedConj w w.property)) :
    C.twistPi (C.toPi (C.middleEmbedding w hp A)) = C.toPi (C.middleEmbedding w hp A) :=
  C.twistPi_toPi_of_multiplier_eq_one (C.multiplier_unitaryInclusion _)

theorem middleEmbedding_mem_N {A : unitaryTwo (C.unitary.fixedConj w w.property)}
    (hA : (A : GL (Fin 2) (C.unitary.B w)) ∈ upperUnipotent 2 (C.unitary.B w)) :
    C.middleEmbedding w hp A ∈ C.N := by
  have hA' := (mem_upperUnipotent_iff _ _ _).mp hA
  refine C.mem_N_of_component (C.twistPi_toPi_middleEmbedding w hp A) (w := w) ?_
    (fun v hv _ => C.toPi_middleEmbedding_of_ne w hp A hv)
  rw [toPi_middleEmbedding_self]
  exact blockEmbed_mem_upperUnipotent (pairEmbedding_strictMono (lt_of_adjacent hp)) hA'.1 hA'.2

theorem middleEmbedding_mem_oppositeRadical {A : unitaryTwo (C.unitary.fixedConj w w.property)}
    (hA : (A : GL (Fin 2) (C.unitary.B w)) ∈ lowerUnipotent 2 (C.unitary.B w)) :
    C.middleEmbedding w hp A ∈ C.oppositeRadical := by
  have hA' := (mem_lowerUnipotent_iff _ _ _).mp hA
  refine C.mem_oppositeRadical_of_component (C.twistPi_toPi_middleEmbedding w hp A) (w := w)
    ?_ (fun v hv _ => C.toPi_middleEmbedding_of_ne w hp A hv)
  rw [toPi_middleEmbedding_self]
  exact blockEmbed_mem_lowerUnipotent (pairEmbedding_strictMono (lt_of_adjacent hp)) hA'.1 hA'.2

theorem middleEmbedding_mem_T {A : unitaryTwo (C.unitary.fixedConj w w.property)}
    (hA : (A : GL (Fin 2) (C.unitary.B w)).val.IsDiag) :
    C.middleEmbedding w hp A ∈ C.T := by
  refine C.mem_T_of_component (C.twistPi_toPi_middleEmbedding w hp A) (w := w) ?_
    (fun v hv _ => C.toPi_middleEmbedding_of_ne w hp A hv)
  rw [toPi_middleEmbedding_self]
  exact blockEmbed_isDiag (middlePair hp) hA

theorem middleEmbedding_mem_K [IsTopologicalRing S] [T2Space S] [NeZero n]
    {A : unitaryTwo (C.unitary.fixedConj w w.property)}
    (hA : (A : GL (Fin 2) (C.unitary.B w)) ∈ integralMatrices (C.unitary.B w) 2) :
    C.middleEmbedding w hp A ∈ C.K.subgroup := by
  refine C.mem_K_of_component (C.twistPi_toPi_middleEmbedding w hp A) (w := w) ?_
    (fun v hv _ => C.toPi_middleEmbedding_of_ne w hp A hv)
  rw [toPi_middleEmbedding_self]
  rw [mem_integralMatrices_iff] at hA
  exact blockEmbed_mem_integralMatrices _ hA.1 hA.2

/-- The coordinate `(p, p̄)` at `w` of `Φ(A)` is the upper right entry of `A`. -/
theorem middleCoordinate_middleEmbedding (A : unitaryTwo (C.unitary.fixedConj w w.property)) :
    (C.toPi (C.middleEmbedding w hp A) w).val p p.rev =
      (A : GL (Fin 2) (C.unitary.B w)).val 0 1 := by
  rw [toPi_middleEmbedding_self]
  exact blockEmbed_apply_range (middlePair hp) _ 0 1

/-- `Φ` is continuous. -/
theorem continuous_middleEmbedding [IsTopologicalRing S] [T2Space S] [NeZero n] :
    Continuous (C.middleEmbedding w hp) := by
  refine C.continuous_of_twistPi (C.twistPi_toPi_middleEmbedding w hp) fun v => Or.inl ?_
  by_cases h1 : v = w
  · subst h1
    exact ((continuous_blockEmbed _).comp continuous_subtype_val).congr fun A =>
      (C.toPi_middleEmbedding_self w hp A).symm
  · have hc : Continuous fun _ : unitaryTwo (C.unitary.fixedConj w w.property) =>
        (1 : GeneralLinear n (C.unitary.B v)) := continuous_const
    exact hc.congr fun A => (C.toPi_middleEmbedding_of_ne w hp A h1).symm

end Embedding

section Rep

variable [IsTopologicalRing S] [T2Space S] [NeZero n]
  (w : C.unitary.FixedIndex) {p : Fin n} (hp : p.rev.val = p.val + 1)

/-- The Weyl representative of `(p p̄)` at `w`. -/
def middleRep (w : C.unitary.FixedIndex) (p : Fin n) :
    C.principalSeriesBorel.WeylRepresentative :=
  C.permRepresentative (C.isMirrorFamily_middlePerm w p)

theorem middleRep_element :
    ((C.middleRep w p).element : C.G) = C.permElement (C.isMirrorFamily_middlePerm w p) := rfl

/-- The Weyl representative is the image of the Weyl element of `GL₂`. -/
theorem middleEmbedding_swap :
    C.middleEmbedding w hp (unitaryTwoSwap _) =
      C.permElement (C.isMirrorFamily_middlePerm w p) := by
  have hσ := C.isMirrorFamily_middlePerm w p
  apply C.toPi_injective
  funext v
  rw [C.toPi_permElement hσ]
  change _ = permutation n _ (C.middlePerm w p v)
  by_cases h1 : v = w
  · subst h1
    rw [toPi_middleEmbedding_self, middlePerm_self]
    exact blockEmbed_swapTwo p p.rev _
  · rw [C.toPi_middleEmbedding_of_ne w hp _ h1, middlePerm_of_ne _ w p h1, map_one]

/-- Conjugating the image of `Φ` by the Weyl representative is `Φ` of the conjugate by `w₀`. -/
theorem middleRep_inv_conj (A : unitaryTwo (C.unitary.fixedConj w w.property)) :
    ((C.middleRep w p).element : C.G)⁻¹ * C.middleEmbedding w hp A *
      (C.middleRep w p).element =
        C.middleEmbedding w hp ((unitaryTwoSwap _)⁻¹ * A * unitaryTwoSwap _) := by
  rw [middleRep_element, map_mul, map_mul, map_inv, middleEmbedding_swap]

include hp in
/-- An element of `N` has vanishing coordinate `(p, p̄)` at `w` exactly when its conjugate by
the Weyl representative stays in `N`. -/
theorem middleCoordinate_eq_zero_iff {u : C.G} (hu : u ∈ C.N) :
    (C.toPi u w).val p p.rev = 0 ↔
      ((C.middleRep w p).element : C.G)⁻¹ * u * (C.middleRep w p).element ∈ C.N := by
  have hσ := C.isMirrorFamily_middlePerm w p
  rw [middleRep_element]
  constructor
  · intro h0
    have hg : C.twistPi (C.toPi ((C.permElement hσ)⁻¹ * u * C.permElement hσ)) =
        C.toPi ((C.permElement hσ)⁻¹ * u * C.permElement hσ) :=
      C.twistPi_toPi_mul (C.twistPi_toPi_mul
        (C.twistPi_toPi_inv (C.twistPi_toPi_permElement hσ)) (C.twistPi_toPi_of_mem_N hu))
        (C.twistPi_toPi_permElement hσ)
    refine C.mem_N_of_components hg (w := (w : C.unitary.W)) ?_ ?_
    · have hU := (mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hu w)
      rw [mem_upperUnipotent_iff]
      refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · rw [C.toPi_permElement_conj_entry hσ, middlePerm_self]
        by_cases hpq' : j = p ∧ i = p.rev
        · obtain ⟨rfl, rfl⟩ := hpq'
          rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
          exact h0
        · exact hU.1 _ _ (swap_lt_swap_of_adjacent hp hji hpq')
      · rw [C.toPi_permElement_conj_entry hσ]
        exact hU.2 _
    · intro v hv _
      have hU := (mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hu v)
      rw [mem_upperUnipotent_iff]
      refine ⟨fun i j hji => ?_, fun i => ?_⟩
      · rw [C.toPi_permElement_conj_entry hσ, middlePerm_of_ne _ w p hv]
        exact hU.1 i j hji
      · rw [C.toPi_permElement_conj_entry hσ]
        exact hU.2 _
  · intro hN
    have hU := (mem_upperUnipotent_iff _ _ _).mp (C.toPi_mem_upperUnipotent hN w)
    have h := hU.1 p.rev p (lt_of_adjacent hp)
    rwa [C.toPi_permElement_conj_entry hσ, middlePerm_self, Equiv.swap_apply_right,
      Equiv.swap_apply_left] at h

omit [LinearOrder C.unitary.W] [IsTopologicalRing S] [T2Space S] [NeZero n] in
include hp in
/-- The coordinate `(p, p̄)` at `w` of an element of `N` lies on the skew line. -/
theorem middleCoordinate_conj {u : C.G} (hu : u ∈ C.N) :
    C.unitary.fixedConj w w.property ((C.toPi u w).val p p.rev) =
      -(C.toPi u w).val p p.rev := by
  have h := C.toPi_entry_of_twistPi_fixed (C.twistPi_toPi_of_mem_N hu) w p p.rev
  rw [Fin.rev_rev, upperUnipotent_inv_entry_adjacent (C.toPi_mem_upperUnipotent hu w) hp,
    map_neg] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, ← eq_neg_iff_add_eq_zero] at h
  exact h

section Param

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  (P : FixedFieldParameter (C.unitary.B w) (C.unitary.fixedConj w w.property) L)

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem middleEmbedding_rootElement_mem_N (t : L) :
    C.middleEmbedding w hp (P.rootElement t) ∈ C.N :=
  C.middleEmbedding_mem_N w hp (upperRoot_mem_upperUnipotent _)

/-- `Φ(!![1, ι(t) δ; 0, 1])` lies in the intertwining radical of the transposition. -/
theorem middleEmbedding_rootElement_mem_intertwiningRadical (t : L) :
    C.middleEmbedding w hp (P.rootElement t) ∈
      C.principalSeriesBorel.intertwiningRadical (C.middleRep w p) := by
  rw [PrincipalSeries.BorelData.mem_intertwiningRadical_iff']
  refine ⟨C.middleEmbedding_rootElement_mem_N w hp P t, ?_⟩
  rw [middleRep_inv_conj]
  apply C.middleEmbedding_mem_oppositeRadical w hp
  change (swapTwo⁻¹ * upperRoot (P.root t) * swapTwo : GL (Fin 2) (C.unitary.B w)) ∈ _
  rw [mem_lowerUnipotent_iff]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [swapTwo_conj_upperRoot_val]
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [swapTwo_conj_upperRoot_val]
    fin_cases i <;> simp

/-- The coordinate of the root group: `g ↦ r((g_w)_{p p̄} δ⁻¹)`. -/
def middleCoordinate (g : C.G) : L := P.coord ((C.toPi g w).val p p.rev)

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem middleCoordinate_rootElement (t : L) :
    C.middleCoordinate w P (p := p) (C.middleEmbedding w hp (P.rootElement t)) = t := by
  rw [middleCoordinate, middleCoordinate_middleEmbedding]
  exact P.coord_root t

omit [LinearOrder C.unitary.W] [IsTopologicalRing S] [T2Space S] [NeZero n] in
include hp in
theorem middleCoordinate_mul {u v : C.G} (hu : u ∈ C.N) (hv : v ∈ C.N) :
    C.middleCoordinate w P (p := p) (u * v) =
      C.middleCoordinate w P (p := p) u + C.middleCoordinate w P (p := p) v := by
  rw [middleCoordinate, middleCoordinate, middleCoordinate, map_mul, Pi.mul_apply,
    upperUnipotent_mul_entry_adjacent (C.toPi_mem_upperUnipotent hu w)
      (C.toPi_mem_upperUnipotent hv w) hp, P.coord_add]

include hp in
theorem middleCoordinate_eq_zero_iff' {u : C.G} (hu : u ∈ C.N) :
    C.middleCoordinate w P (p := p) u = 0 ↔
      ((C.middleRep w p).element : C.G)⁻¹ * u * (C.middleRep w p).element ∈ C.N := by
  rw [middleCoordinate, P.coord_eq_zero_iff (C.middleCoordinate_conj w hp hu)]
  exact C.middleCoordinate_eq_zero_iff w hp hu

omit [LinearOrder C.unitary.W] in
theorem continuous_middleCoordinate :
    Continuous (C.middleCoordinate w P (p := p)) :=
  P.continuous_coord.comp (C.continuous_coordinate w p p.rev)

/-- The parametrization `t ↦ Φ(!![1, ι(t) δ; 0, 1])` of the intertwining radical. -/
def middleParam :
    L ≃ₜ C.principalSeriesBorel.intertwiningRadical (C.middleRep w p) :=
  PrincipalSeries.BorelData.paramEquiv (C.middleRep w p)
    (fun t => C.middleEmbedding w hp (P.rootElement t))
    (C.middleEmbedding_rootElement_mem_intertwiningRadical w hp P)
    (fun a b => by rw [P.rootElement_add, map_mul])
    (C.middleCoordinate w P (p := p))
    (C.middleCoordinate_rootElement w hp P)
    (fun _ hu _ hv => C.middleCoordinate_mul w hp P hu hv)
    (fun _ hu => C.middleCoordinate_eq_zero_iff' w hp P hu)
    C.N_inf_oppositeRadical
    ((C.continuous_middleEmbedding w hp).comp
      (continuous_induced_rng.mpr (continuous_upperRoot.comp P.continuous_root)))
    (C.continuous_middleCoordinate w P)

theorem middleParam_apply (t : L) :
    ((C.middleParam w hp P t : C.principalSeriesBorel.intertwiningRadical (C.middleRep w p)) :
      C.G) = C.middleEmbedding w hp (P.rootElement t) := rfl

theorem middleParam_add (s t : L) :
    C.middleParam w hp P (s + t) = C.middleParam w hp P s * C.middleParam w hp P t :=
  Subtype.ext (by
    rw [Subgroup.coe_mul, middleParam_apply, middleParam_apply, middleParam_apply,
      P.rootElement_add, map_mul])

/-- The coroot `x ↦ Φ(diag(ι x, ι x⁻¹))`, as a map into the torus. -/
def middleCoroot : Lˣ →* C.principalSeriesBorel.borel.M :=
  ((C.middleEmbedding w hp).comp P.torus).codRestrict _ fun _ =>
    C.middleEmbedding_mem_T w hp (torusTwo_isDiag _)

theorem middleCoroot_coe (x : Lˣ) :
    ((C.middleCoroot w hp P x : C.principalSeriesBorel.borel.M) : C.G) =
      C.middleEmbedding w hp (P.torus x) := rfl

theorem middleCoroot_conj (x : Lˣ) (t : L) :
    ((C.middleCoroot w hp P x : C.principalSeriesBorel.borel.M) : C.G) *
        C.middleEmbedding w hp (P.rootElement t) *
        ((C.middleCoroot w hp P x : C.principalSeriesBorel.borel.M) : C.G)⁻¹ =
      C.middleEmbedding w hp (P.rootElement ((x : L) ^ 2 * t)) := by
  rw [middleCoroot_coe, ← map_inv (C.middleEmbedding w hp),
    ← map_mul (C.middleEmbedding w hp), ← map_mul (C.middleEmbedding w hp),
    P.torus_conj_rootElement]

theorem leviConj_middleCoroot (x : Lˣ) :
    C.principalSeriesBorel.leviConj (C.middleRep w p).element (C.middleCoroot w hp P x) =
      (C.middleCoroot w hp P x)⁻¹ := by
  apply Subtype.ext
  rw [PrincipalSeries.BorelData.leviConj_apply, middleCoroot_coe, middleRep_inv_conj,
    P.swap_conj_torus, map_inv, Subgroup.coe_inv, middleCoroot_coe]

theorem middleCoroot_mem_K [IsNonarchimedeanLocalField L] (v : Lˣ)
    (hv : FML.ord L (v : L) = 0) :
    ((C.middleCoroot w hp P v : C.principalSeriesBorel.borel.M) : C.G) ∈ C.K.subgroup := by
  have hv1 : (v : L) ∈ (valuation L).integer :=
    (FML.ord_nonneg_iff_mem_integer _ _).mp hv.ge
  have hv2 : (v : L)⁻¹ ∈ (valuation L).integer := by
    apply (FML.ord_nonneg_iff_mem_integer _ _).mp
    have h := FML.ord_mul L (v : L) (v : L)⁻¹
    rw [mul_inv_cancel₀ v.ne_zero, FML.ord_one, hv, zero_add] at h
    exact h.le
  rw [middleCoroot_coe]
  apply C.middleEmbedding_mem_K w hp
  rw [P.torus_coe]
  apply torusTwo_mem_integralMatrices
  · exact (P.embed_mem_integer _).mpr hv1
  · change (P.embed (v : L))⁻¹ ∈ _
    rw [← map_inv₀]
    exact (P.embed_mem_integer _).mpr hv2

theorem middleEmbedding_rootElement_mem_K_iff (t : L) :
    C.middleEmbedding w hp (P.rootElement t) ∈ C.K.subgroup ↔ t ∈ (valuation L).integer := by
  rw [← P.root_mem_integer_iff]
  constructor
  · intro h
    have h1 := (C.mem_K_iff_integralMatrices _).mp h w
    rw [mem_integralMatrices_iff] at h1
    have h2 := h1.1 p p.rev
    rwa [middleCoordinate_middleEmbedding, P.rootElement_coe, upperRoot_val] at h2
  · intro ht
    exact C.middleEmbedding_mem_K w hp (upperRoot_mem_integralMatrices ht)

/-- The rank-one Iwasawa decomposition of `s⁻¹ Φ(!![1, ι(a) δ; 0, 1])` for `a` of negative
order. -/
theorem middleRep_inv_mul_middleEmbedding [IsNonarchimedeanLocalField L] (a : L) (ha : a ≠ 0)
    (hord : FML.ord L a < 0) :
    ∃ u ∈ C.N, ∃ k ∈ C.K.subgroup,
      ((C.middleRep w p).element : C.G)⁻¹ * C.middleEmbedding w hp (P.rootElement a) =
        u * ((C.middleCoroot w hp P (Units.mk0 a ha)⁻¹ : C.principalSeriesBorel.borel.M) :
          C.G) * k := by
  have hinv : a⁻¹ ∈ (valuation L).integer := by
    apply (FML.ord_nonneg_iff_mem_integer _ _).mp
    have h := FML.ord_mul L a a⁻¹
    rw [mul_inv_cancel₀ ha, FML.ord_one] at h
    by_contra hlt
    have hlt' : FML.ord L a⁻¹ < 0 := lt_of_not_ge hlt
    have : FML.ord L a + FML.ord L a⁻¹ < 0 := by
      have hne : FML.ord L a ≠ ⊤ := (FML.ord_ne_top_iff _).mpr ha
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
      have hne' : FML.ord L a⁻¹ ≠ ⊤ := (FML.ord_ne_top_iff _).mpr (inv_ne_zero ha)
      obtain ⟨m', hm'⟩ := WithTop.ne_top_iff_exists.mp hne'
      have h1 : m < 0 := by rw [← hm] at hord; exact_mod_cast hord
      have h2 : m' < 0 := by rw [← hm'] at hlt'; exact_mod_cast hlt'
      rw [← hm, ← hm', ← WithTop.coe_add]
      exact_mod_cast (show m + m' < 0 by omega)
    rw [← h] at this
    exact lt_irrefl _ this
  have hb : P.root a ≠ 0 := P.root_ne_zero ha
  have hbc : C.unitary.fixedConj w w.property (P.root a)⁻¹ = -(P.root a)⁻¹ := by
    rw [map_inv₀, P.conj_root, inv_neg]
  have hbint : (P.root a)⁻¹ ∈ (valuation (C.unitary.B w)).integer := by
    rw [FixedFieldParameter.root, mul_inv, ← map_inv₀]
    exact Subring.mul_mem _ ((P.embed_mem_integer _).mpr hinv) P.skew_inv_mem_integer
  let Y : unitaryTwo (C.unitary.fixedConj w w.property) :=
    ⟨upperRoot (P.root a)⁻¹, upperRoot_mem_unitaryTwo _ hbc⟩
  let T := P.torus (Units.mk0 a ha)⁻¹
  let k := (Y * T)⁻¹ * ((unitaryTwoSwap _)⁻¹ * P.rootElement a)
  have hu : Units.map P.embed.toMonoidHom (Units.mk0 a ha) * (Units.mk0 (P.root a) hb)⁻¹ =
      (Units.mk0 P.skew P.skew_ne_zero)⁻¹ := by
    apply Units.ext
    simp only [Units.val_mul, Units.coe_map, Units.val_inv_eq_inv_val, Units.val_mk0]
    change P.embed a * (P.embed a * P.skew)⁻¹ = P.skew⁻¹
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ((map_ne_zero P.embed).mpr ha), one_mul]
  have hT : (T : GL (Fin 2) (C.unitary.B w)) =
      (torusTwo (Units.map P.embed.toMonoidHom (Units.mk0 a ha)))⁻¹ := by
    rw [P.torus_coe, map_inv, map_inv]
  have hY : (Y : GL (Fin 2) (C.unitary.B w)) = upperRoot (P.root a)⁻¹ := rfl
  have hs : (((unitaryTwoSwap _)⁻¹ * P.rootElement a :
      unitaryTwo (C.unitary.fixedConj w w.property)) : GL (Fin 2) (C.unitary.B w)) =
      swapTwo⁻¹ * upperRoot (P.root a) := rfl
  have hk : (k : GL (Fin 2) (C.unitary.B w)) =
      (torusTwo (Units.mk0 P.skew P.skew_ne_zero))⁻¹ * lowerTwo (P.root a)⁻¹ := by
    change (((Y * T)⁻¹ * ((unitaryTwoSwap _)⁻¹ * P.rootElement a) :
      unitaryTwo (C.unitary.fixedConj w w.property)) : GL (Fin 2) (C.unitary.B w)) = _
    have hδ : (torusTwo (Units.mk0 P.skew P.skew_ne_zero))⁻¹ =
        torusTwo (Units.map P.embed.toMonoidHom (Units.mk0 a ha)) *
          (torusTwo (Units.mk0 (P.root a) hb))⁻¹ := by
      rw [← map_inv, ← hu, map_mul, map_inv]
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, hs, hT, hY,
      swapTwo_inv_mul_upperRoot hb, hδ]
    group
  refine ⟨C.middleEmbedding w hp Y, C.middleEmbedding_mem_N w hp (upperRoot_mem_upperUnipotent _),
    C.middleEmbedding w hp k, C.middleEmbedding_mem_K w hp ?_, ?_⟩
  · rw [hk]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _
      (torusTwo_mem_integralMatrices P.skew_mem_integer P.skew_inv_mem_integer))
      (lowerTwo_mem_integralMatrices hbint)
  · rw [middleRep_element, ← C.middleEmbedding_swap w hp, ← map_inv (C.middleEmbedding w hp),
      ← map_mul (C.middleEmbedding w hp), middleCoroot_coe, ← map_mul (C.middleEmbedding w hp),
      ← map_mul (C.middleEmbedding w hp)]
    exact congrArg (C.middleEmbedding w hp) (mul_inv_cancel_left (Y * T) _).symm

/-- The value `χ(Φ(diag(ι ϖ_L, ι ϖ_L⁻¹)))` of an unramified character at the coroot of the
middle reflection, evaluated at the uniformizer `ϖ_L` of `L`. -/
abbrev middleCorootValue [IsNonarchimedeanLocalField L]
    (χ : C.principalSeriesBorel.UnramifiedCharacter) : ℂ :=
  (χ.toMonoidHom (C.middleCoroot w hp P (Units.mk0 (LocalField.uniformizer L)
    (LocalField.uniformizer_ne_zero _))) : ℂ)

/-- **The spherical integral of the middle reflection of a fixed factor.** For the
transposition `(p p̄)` at a fixed index, with `p̄ = p + 1`, a parameter `L` of the fixed field
of the conjugation of `B_w`, `z = χ(Φ(diag(ι ϖ_L, ι ϖ_L⁻¹)))` and `|z| < 1`, the integral of
`φ_{K,χ}(s⁻¹ u g)` over `U_s` is `(1 - q_L⁻¹ z) / (1 - z) · φ_{K,χ}(g)`, given the modulus
identity `δ^{1/2}(s⁻¹ m s) δ_{U_s}(m) = δ^{1/2}(m)` on the torus. -/
theorem hasSphericalIntegral_middleStep [IsNonarchimedeanLocalField L]
    (hB : C.principalSeriesBorel.IsIwasawa)
    (hMop : C.principalSeriesBorel.borel.M ≤
      Subgroup.normalizer (C.principalSeriesBorel.opposite : Set C.G))
    (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (hδ : ∀ m : C.principalSeriesBorel.borel.M,
      (C.principalSeriesBorel.borel.halfModulus
        (C.principalSeriesBorel.leviConj (C.middleRep w p).element m) : ℂ) *
      (((C.principalSeriesBorel.radicalModulus hMop (C.middleRep w p) m :
        NNReal) : ℝ) : ℂ) = C.principalSeriesBorel.borel.halfModulus m)
    (hz : ‖C.middleCorootValue w hp P χ‖ < 1) :
    hB.HasSphericalIntegral (C.middleRep w p) χ
      ((1 - (LocalField.residueCardinality L : ℂ)⁻¹ * C.middleCorootValue w hp P χ) /
        (1 - C.middleCorootValue w hp P χ)) :=
  hB.hasSphericalIntegral_coroot hMop (C.middleRep w p) χ hδ (C.middleParam w hp P)
    (C.middleParam_add w hp P)
    (fun t => C.middleEmbedding_rootElement_mem_K_iff w hp P t)
    (C.middleCoordinate w P (p := p))
    (C.middleCoordinate_rootElement w hp P)
    (fun _ hu _ hv => C.middleCoordinate_mul w hp P hu hv)
    (fun _ hu => C.middleCoordinate_eq_zero_iff' w hp P hu)
    (C.middleCoroot w hp P) (fun x t => C.middleCoroot_conj w hp P x t)
    (C.leviConj_middleCoroot w hp P) (fun v hv => C.middleCoroot_mem_K w hp P v hv)
    (fun a ha hord => C.middleRep_inv_mul_middleEmbedding w hp P a ha hord) hz

/-- The `|χ|` companion of `hasSphericalIntegral_middleStep`. -/
theorem hasSphericalIntegral_middleStep_abs [IsNonarchimedeanLocalField L]
    (hB : C.principalSeriesBorel.IsIwasawa)
    (hMop : C.principalSeriesBorel.borel.M ≤
      Subgroup.normalizer (C.principalSeriesBorel.opposite : Set C.G))
    (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (hδ : ∀ m : C.principalSeriesBorel.borel.M,
      (C.principalSeriesBorel.borel.halfModulus
        (C.principalSeriesBorel.leviConj (C.middleRep w p).element m) : ℂ) *
      (((C.principalSeriesBorel.radicalModulus hMop (C.middleRep w p) m :
        NNReal) : ℝ) : ℂ) = C.principalSeriesBorel.borel.halfModulus m)
    (hz : ‖C.middleCorootValue w hp P χ‖ < 1) :
    hB.HasSphericalIntegral (C.middleRep w p) χ.abs
      ((1 - (LocalField.residueCardinality L : ℂ)⁻¹ *
          ((‖C.middleCorootValue w hp P χ‖ : ℝ) : ℂ)) /
        (1 - ((‖C.middleCorootValue w hp P χ‖ : ℝ) : ℂ))) :=
  hB.hasSphericalIntegral_coroot_abs hMop (C.middleRep w p) χ hδ (C.middleParam w hp P)
    (C.middleParam_add w hp P)
    (fun t => C.middleEmbedding_rootElement_mem_K_iff w hp P t)
    (C.middleCoordinate w P (p := p))
    (C.middleCoordinate_rootElement w hp P)
    (fun _ hu _ hv => C.middleCoordinate_mul w hp P hu hv)
    (fun _ hu => C.middleCoordinate_eq_zero_iff' w hp P hu)
    (C.middleCoroot w hp P) (fun x t => C.middleCoroot_conj w hp P x t)
    (C.leviConj_middleCoroot w hp P) (fun v hv => C.middleCoroot_mem_K w hp P v hv)
    (fun a ha hord => C.middleRep_inv_mul_middleEmbedding w hp P a ha hord) hz

/-- **The spherical integral of the middle reflection of a fixed factor of the similitude
group.** If `2` is a unit in the multiplier algebra, then for the transposition `(p p̄)` at a
fixed index, with `p̄ = p + 1`, a parameter `L` of the fixed field of the conjugation of `B_w`,
and `z = χ(Φ(diag(ι ϖ_L, ι ϖ_L⁻¹)))` with `|z| < 1`, the integral of `φ_{K,χ}(s⁻¹ u g)` over
`U_s` is `(1 - q_L⁻¹ z) / (1 - z) · φ_{K,χ}(g)`. -/
theorem principalSeriesBorel_hasSphericalIntegral_middleStep [IsNonarchimedeanLocalField L]
    (h2 : IsUnit (2 : S))
    (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (hz : ‖C.middleCorootValue w hp P χ‖ < 1) :
    (C.principalSeriesBorel_isIwasawa h2).HasSphericalIntegral (C.middleRep w p) χ
      ((1 - (LocalField.residueCardinality L : ℂ)⁻¹ * C.middleCorootValue w hp P χ) /
        (1 - C.middleCorootValue w hp P χ)) :=
  C.hasSphericalIntegral_middleStep w hp P (C.principalSeriesBorel_isIwasawa h2)
    (C.principalSeriesBorel_le_normalizer_opposite h2) χ
    (C.principalSeriesBorel_halfModulus_leviConj_mul_radicalModulus h2
      (C.principalSeriesBorel_le_normalizer_opposite h2) _) hz

/-- The `|χ|` companion of `principalSeriesBorel_hasSphericalIntegral_middleStep`. -/
theorem principalSeriesBorel_hasSphericalIntegral_middleStep_abs [IsNonarchimedeanLocalField L]
    (h2 : IsUnit (2 : S))
    (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (hz : ‖C.middleCorootValue w hp P χ‖ < 1) :
    (C.principalSeriesBorel_isIwasawa h2).HasSphericalIntegral (C.middleRep w p) χ.abs
      ((1 - (LocalField.residueCardinality L : ℂ)⁻¹ *
          ((‖C.middleCorootValue w hp P χ‖ : ℝ) : ℂ)) /
        (1 - ((‖C.middleCorootValue w hp P χ‖ : ℝ) : ℂ))) :=
  C.hasSphericalIntegral_middleStep_abs w hp P (C.principalSeriesBorel_isIwasawa h2)
    (C.principalSeriesBorel_le_normalizer_opposite h2) χ
    (C.principalSeriesBorel_halfModulus_leviConj_mul_radicalModulus h2
      (C.principalSeriesBorel_le_normalizer_opposite h2) _) hz


end Param

end Rep

end SimilitudeModel

end

end Langlands.BaseChange.Unitary
