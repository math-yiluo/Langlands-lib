import Langlands.Endoscopy.Data.Localization
import Langlands.Endoscopy.Generic.Semisimple
import Langlands.Stabilization.Elliptic.UntwistedOutFinite
import Langlands.Stabilization.Elliptic.OpenKernel

/-! # Endoscopic data as extensions of the Galois group

The dual side of an endoscopic datum in the sense of Kottwitz, *Stable trace formula:
cuspidal tempered terms* (1984), (7.1.1)–(7.1.2), in the matrix model of the L-group: a
closed subgroup of `ᴸG` projecting onto the Galois group, whose kernel is the identity
component of the centralizer of `s`. Conjugation by any lift of `σ` induces the outer
action of `σ` on the endoscopic dual group. No section of the projection is required.
-/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data
open scoped Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

/-- The inner automorphisms of a group. -/
def innerAut (G : Type*) [Group G] : Subgroup (MulAut G) :=
  (MulAut.conj : G →* MulAut G).range

instance innerAut_normal (G : Type*) [Group G] : (innerAut G).Normal where
  conj_mem := by
    rintro _ ⟨h, rfl⟩ φ
    refine ⟨φ h, MulEquiv.ext fun y => ?_⟩
    rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_apply, map_mul,
      map_mul, map_inv, MulAut.apply_inv_self]

variable {W : Type u} [Group W] [TopologicalSpace W]

/-- An endoscopic datum on the dual side, after Kottwitz (1984), (7.1.1)–(7.1.2): a closed
subgroup `𝓗` of the matrix L-group, projecting onto `W`, whose intersection with `Ĝ` is the
identity component `Ĥ` of the centralizer of the semisimple element `s ∈ Ĝ`. The conjugation
action of `𝓗` on `Ĥ` induces the outer action of `W`, which is required to be trivial on an
open subgroup. The cocycle `cocycle` records the condition `ad s (g, w) = (a(w) g, w)`. -/
structure ExtensionDatum (L : MatrixLGroup W) where
  /-- The subgroup `𝓗` of the L-group. -/
  group : Subgroup (ComplexGL L.n × W)
  le : group ≤ L.group
  /-- `𝓗` is closed in `ᴸG`. -/
  isClosed : IsClosed {x : L.group | (x : ComplexGL L.n × W) ∈ group}
  /-- `𝓗` projects onto `W`: every `w` has a lift. -/
  onto : ∀ w : W, ∃ g, (g, w) ∈ group
  /-- The element `s` of `Ĝ`. -/
  s : ComplexGL L.n
  s_mem : s ∈ L.dual
  semisimple : Module.End.IsSemisimple (Matrix.toLin' s.val)
  /-- `𝓗 ∩ Ĝ` is the identity component of the centralizer of `s` in `Ĝ`. -/
  dual_eq : {g | MonoidHom.inl (ComplexGL L.n) W g ∈ group} =
    connectedComponentIn {g | g ∈ L.dual ∧ s * g = g * s} 1
  /-- Lifts of the elements of an open subgroup act on `Ĥ` by inner automorphisms of `Ĥ`. -/
  outer_open : ∃ U : Subgroup W, IsOpen (U : Set W) ∧ ∀ x ∈ group, x.2 ∈ U →
    ∃ h, (h, (1 : W)) ∈ group ∧ ∀ y, (y, (1 : W)) ∈ group → x.1 * y * x.1⁻¹ = h * y * h⁻¹
  /-- The cocycle `a` of the condition `ad s (g, w) = (a(w) g, w)`. -/
  cocycle : W → ComplexGL L.n
  isCocycle : IsCocycle L cocycle
  conj : ∀ x ∈ group, (s, (1 : W)) * x * (s, (1 : W))⁻¹ = (cocycle x.2, (1 : W)) * x

namespace ExtensionDatum

variable {L : MatrixLGroup W}

/-- The endoscopic dual group `Ĥ = 𝓗 ∩ Ĝ`. -/
def dual (D : ExtensionDatum L) : Subgroup (ComplexGL L.n) :=
  D.group.comap (MonoidHom.inl (ComplexGL L.n) W)

theorem mem_dual_iff (D : ExtensionDatum L) (g : ComplexGL L.n) :
    g ∈ D.dual ↔ (g, (1 : W)) ∈ D.group :=
  Iff.rfl

/-- The centre `Z(Ĥ)` of the endoscopic dual group. -/
def centre (D : ExtensionDatum L) : Subgroup (ComplexGL L.n) :=
  D.dual ⊓ Subgroup.centralizer (D.dual : Set (ComplexGL L.n))

/-- An equivalence from `D₁` to `D₂` (Kottwitz (1984), §7.1; Kottwitz–Shelstad (2.1.5)): an
element `x ∈ Ĝ` with `x 𝓗₁ x⁻¹ = 𝓗₂` and `x s₁ x⁻¹ ∈ Z(Ĝ) s₂`. -/
def IsEquivalence (D₁ D₂ : ExtensionDatum L) (x : ComplexGL L.n) : Prop :=
  x ∈ L.dual ∧ ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D₁.group = D₂.group ∧
    ∃ z ∈ center L, x * D₁.s * x⁻¹ = z * D₂.s

/-- Two data are equivalent. -/
def Equivalent (D₁ D₂ : ExtensionDatum L) : Prop :=
  ∃ x, IsEquivalence D₁ D₂ x

variable (D : ExtensionDatum L)

/-- The self-equivalences of the datum, a subgroup of `Ĝ`. -/
def aut : Subgroup (ComplexGL L.n) where
  carrier := {x | IsEquivalence D D x}
  one_mem' := by
    refine ⟨L.dual.one_mem, by rw [map_one, map_one, one_smul], 1, (center L).one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨hx, hxG, zx, hzx, hxs⟩ ⟨hy, hyG, zy, hzy, hys⟩
    refine ⟨L.dual.mul_mem hx hy, ?_, zy * zx, (center L).mul_mem hzy hzx, ?_⟩
    · rw [map_mul, map_mul, mul_smul, hyG, hxG]
    · have hc : x * zy = zy * x := Subgroup.mem_centralizer_iff.mp hzy.2 x hx
      calc x * y * D.s * (x * y)⁻¹ = x * (y * D.s * y⁻¹) * x⁻¹ := by group
        _ = x * zy * D.s * x⁻¹ := by rw [hys]; group
        _ = zy * (x * D.s * x⁻¹) := by rw [hc]; group
        _ = zy * zx * D.s := by rw [hxs]; group
  inv_mem' := by
    rintro x ⟨hx, hxG, zx, hzx, hxs⟩
    refine ⟨L.dual.inv_mem hx, ?_, zx⁻¹, (center L).inv_mem hzx, ?_⟩
    · rw [map_inv, map_inv, inv_smul_eq_iff, hxG]
    · have hc : x⁻¹ * zx = zx * x⁻¹ :=
        Subgroup.mem_centralizer_iff.mp hzx.2 x⁻¹ (L.dual.inv_mem hx)
      calc x⁻¹ * D.s * x⁻¹⁻¹ = zx⁻¹ * (zx * x⁻¹ * D.s * x) := by group
        _ = zx⁻¹ * (x⁻¹ * (zx * D.s) * x) := by rw [← hc]; group
        _ = zx⁻¹ * D.s := by rw [← hxs]; group

variable {D}

/-- Elements of `Aut` normalize `Ĥ`. -/
theorem conj_mem_dual {x g : ComplexGL L.n} (hx : x ∈ D.aut) (hg : g ∈ D.dual) :
    x * g * x⁻¹ ∈ D.dual := by
  have h := Subgroup.smul_mem_pointwise_smul (MonoidHom.inl (ComplexGL L.n) W g)
    (ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x)) D.group hg
  rw [hx.2.1, ConjAct.toConjAct_smul, ← map_inv, ← map_mul, ← map_mul] at h
  exact h

variable (D)

/-- The self-equivalences acting on `Ĥ` by an inner automorphism of `Ĥ`. -/
def outKernel : Subgroup (ComplexGL L.n) where
  carrier := {x | x ∈ D.aut ∧ ∃ h ∈ D.dual, ∀ y ∈ D.dual, x * y * x⁻¹ = h * y * h⁻¹}
  one_mem' := ⟨D.aut.one_mem, 1, D.dual.one_mem, fun y _ => by group⟩
  mul_mem' := by
    rintro x y ⟨hx, hxh, hxd, hx'⟩ ⟨hy, hyh, hyd, hy'⟩
    refine ⟨D.aut.mul_mem hx hy, hxh * hyh, D.dual.mul_mem hxd hyd, fun g hg => ?_⟩
    have hm : hyh * g * hyh⁻¹ ∈ D.dual :=
      D.dual.mul_mem (D.dual.mul_mem hyd hg) (D.dual.inv_mem hyd)
    calc x * y * g * (x * y)⁻¹ = x * (y * g * y⁻¹) * x⁻¹ := by group
      _ = x * (hyh * g * hyh⁻¹) * x⁻¹ := by rw [hy' g hg]
      _ = hxh * (hyh * g * hyh⁻¹) * hxh⁻¹ := hx' _ hm
      _ = hxh * hyh * g * (hxh * hyh)⁻¹ := by group
  inv_mem' := by
    rintro x ⟨hx, h, hd, hx'⟩
    refine ⟨D.aut.inv_mem hx, h⁻¹, D.dual.inv_mem hd, fun g hg => ?_⟩
    have hy : x⁻¹ * g * x⁻¹⁻¹ ∈ D.dual := conj_mem_dual (D.aut.inv_mem hx) hg
    have key := hx' _ hy
    calc x⁻¹ * g * x⁻¹⁻¹ = h⁻¹ * (h * (x⁻¹ * g * x⁻¹⁻¹) * h⁻¹) * h := by group
      _ = h⁻¹ * (x * (x⁻¹ * g * x⁻¹⁻¹) * x⁻¹) * h := by rw [key]
      _ = h⁻¹ * g * h⁻¹⁻¹ := by group

theorem outKernel_le_aut : D.outKernel ≤ D.aut := fun _ hx => hx.1

instance outKernel_normal : (D.outKernel.subgroupOf D.aut).Normal where
  conj_mem := by
    rintro ⟨n, hn⟩ hnK ⟨g, hg⟩
    rw [Subgroup.mem_subgroupOf] at hnK ⊢
    obtain ⟨-, h, hd, hn'⟩ := hnK
    refine ⟨D.aut.mul_mem (D.aut.mul_mem hg hn) (D.aut.inv_mem hg), g * h * g⁻¹,
      conj_mem_dual hg hd, fun y hy => ?_⟩
    have hy' : g⁻¹ * y * g⁻¹⁻¹ ∈ D.dual := conj_mem_dual (D.aut.inv_mem hg) hy
    have key := hn' _ hy'
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    calc g * n * g⁻¹ * y * (g * n * g⁻¹)⁻¹
        = g * (n * (g⁻¹ * y * g⁻¹⁻¹) * n⁻¹) * g⁻¹ := by group
      _ = g * (h * (g⁻¹ * y * g⁻¹⁻¹) * h⁻¹) * g⁻¹ := by rw [key]
      _ = g * h * g⁻¹ * y * (g * h * g⁻¹)⁻¹ := by group

/-- The group `Out(H, s, η)` of outer automorphisms of the datum (Kottwitz (1984), §7.1). -/
abbrev Out : Type := D.aut ⧸ D.outKernel.subgroupOf D.aut

/-- The datum is elliptic: the identity component of `Z(Ĥ)^Γ`, the elements of `Ĥ`
centralizing `𝓗`, lies in `Z(Ĝ)`. -/
def IsElliptic : Prop :=
  connectedComponentIn {h | h ∈ D.dual ∧ ∀ x ∈ D.group,
      MonoidHom.inl (ComplexGL L.n) W h * x = x * MonoidHom.inl (ComplexGL L.n) W h} 1 ⊆
    (center L : Set (ComplexGL L.n))

/-! ## Lifts and the outer action -/

variable {D}

/-- Conjugation by the matrix coordinate of an element of `𝓗` preserves `Ĥ`. -/
theorem conj_mem_dual_of_mem {x : ComplexGL L.n × W} (hx : x ∈ D.group) {g : ComplexGL L.n}
    (hg : g ∈ D.dual) : x.1 * g * x.1⁻¹ ∈ D.dual := by
  have h := D.group.mul_mem (D.group.mul_mem hx (Subgroup.mem_comap.mp hg)) (D.group.inv_mem hx)
  have he : x * MonoidHom.inl (ComplexGL L.n) W g * x⁻¹ =
      MonoidHom.inl (ComplexGL L.n) W (x.1 * g * x.1⁻¹) := by
    ext <;> simp
  rw [he] at h
  exact h

/-- Two lifts of the same element of `W` differ by an element of `Ĥ`. -/
theorem inv_mul_mem_dual {x y : ComplexGL L.n × W} (hx : x ∈ D.group) (hy : y ∈ D.group)
    (h : x.2 = y.2) : x.1⁻¹ * y.1 ∈ D.dual := by
  have hm := D.group.mul_mem (D.group.inv_mem hx) hy
  have he : x⁻¹ * y = MonoidHom.inl (ComplexGL L.n) W (x.1⁻¹ * y.1) := by
    ext
    · simp
    · simp [h]
  rw [he] at hm
  exact hm

variable (D)

/-- The projection `𝓗 → W`. -/
def projection : D.group →ₜ* W where
  toFun x := x.val.2
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val.snd

theorem projection_apply (x : D.group) : D.projection x = x.val.2 := rfl

theorem projection_surjective : Function.Surjective D.projection := by
  intro w
  obtain ⟨g, hg⟩ := D.onto w
  exact ⟨⟨(g, w), hg⟩, rfl⟩

/-- The conjugation action of `𝓗` on `Ĥ`. -/
def toAut : D.group →* MulAut D.dual where
  toFun x :=
    { toFun := fun g => ⟨x.val.1 * g * x.val.1⁻¹, conj_mem_dual_of_mem x.property g.property⟩
      invFun := fun g => ⟨x.val.1⁻¹ * g * x.val.1, by
        simpa using conj_mem_dual_of_mem (D.group.inv_mem x.property) g.property⟩
      left_inv := fun g => Subtype.ext (by simp [mul_assoc])
      right_inv := fun g => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun g h => Subtype.ext (by simp [mul_assoc]) }
  map_one' := MulEquiv.ext fun g => Subtype.ext (by simp)
  map_mul' x y := MulEquiv.ext fun g => Subtype.ext (by simp [mul_assoc])

theorem toAut_apply (x : D.group) (g : D.dual) :
    ((D.toAut x g : D.dual) : ComplexGL L.n) = x.val.1 * g * x.val.1⁻¹ := rfl

/-- Elements of `𝓗 ∩ Ĝ` act by inner automorphisms of `Ĥ`. -/
theorem toAut_mem_innerAut {x : D.group} (hx : x ∈ D.projection.toMonoidHom.ker) :
    D.toAut x ∈ innerAut D.dual := by
  have he : x.val = MonoidHom.inl (ComplexGL L.n) W x.val.1 := Prod.ext rfl hx
  have hd : x.val.1 ∈ D.dual := by
    change MonoidHom.inl (ComplexGL L.n) W x.val.1 ∈ D.group
    rw [← he]
    exact x.property
  exact ⟨⟨x.val.1, hd⟩, MulEquiv.ext fun g => Subtype.ext (by
    rw [MulAut.conj_apply, toAut_apply]
    rfl)⟩

/-- The outer action `W → Out(Ĥ)` induced by conjugation by lifts (Kottwitz (1984), §7.1). -/
def outer : W →* MulAut D.dual ⧸ innerAut D.dual :=
  (QuotientGroup.lift D.projection.toMonoidHom.ker
      ((QuotientGroup.mk' (innerAut D.dual)).comp D.toAut)
      (fun _ hx => (QuotientGroup.eq_one_iff _).mpr (D.toAut_mem_innerAut hx))).comp
    (QuotientGroup.quotientKerEquivOfSurjective D.projection.toMonoidHom
      D.projection_surjective).symm.toMonoidHom

/-- The outer action of `w` is the class of conjugation by any lift of `w`. -/
theorem outer_apply (x : D.group) :
    D.outer x.val.2 = (D.toAut x : MulAut D.dual ⧸ innerAut D.dual) := by
  have hx : (QuotientGroup.quotientKerEquivOfSurjective D.projection.toMonoidHom
      D.projection_surjective).symm x.val.2 = (x : D.group ⧸ D.projection.toMonoidHom.ker) := by
    rw [MulEquiv.symm_apply_eq]
    rfl
  unfold outer
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hx, QuotientGroup.lift_mk]
  rfl

/-- The outer action is continuous for the discrete topology on `Out(Ĥ)`: it is trivial
on an open subgroup. -/
theorem exists_open_le_ker_outer : ∃ U : Subgroup W, IsOpen (U : Set W) ∧ U ≤ D.outer.ker := by
  obtain ⟨U, hU, hin⟩ := D.outer_open
  refine ⟨U, hU, fun w hw => ?_⟩
  obtain ⟨g, hg⟩ := D.onto w
  obtain ⟨h, hh, hconj⟩ := hin (g, w) hg hw
  rw [MonoidHom.mem_ker, show w = (⟨(g, w), hg⟩ : D.group).val.2 from rfl, D.outer_apply,
    QuotientGroup.eq_one_iff]
  refine ⟨⟨h, hh⟩, MulEquiv.ext fun y => Subtype.ext ?_⟩
  rw [MulAut.conj_apply, toAut_apply]
  exact (hconj y.val y.property).symm

/-! ## The auxiliary split datum

Pulling `𝓗` back along its own projection `𝓗 → W` gives an endoscopic datum over the group
`𝓗`, with the diagonal section `x ↦ (x.1, x)`. This auxiliary group is not a Weil group;
it carries the split-only constructions of the Library over to extension data. -/

/-- The pullback of the datum along its projection, an endoscopic datum with a section. -/
def auxiliary :
    EndoscopicDatum (L.weilPullback D.projection.toMonoidHom).untwisted
      (D.cocycle ∘ D.projection) where
  group := D.group.comap (overWeilMap L.n D.projection.toMonoidHom)
  le := Subgroup.comap_mono D.le
  isClosed := by
    let p : (L.weilPullback D.projection.toMonoidHom).group → L.group :=
      fun x => ⟨(x.val.1, D.projection x.val.2), x.property⟩
    have hp : Continuous p :=
      ((continuous_subtype_val.fst).prodMk
        (D.projection.continuous.comp continuous_subtype_val.snd)).subtype_mk _
    exact D.isClosed.preimage hp
  s := D.s
  s_mem := by
    change D.s * 1⁻¹ ∈ (L.weilPullback D.projection.toMonoidHom).dual
    rw [dual_weilPullback, inv_one, mul_one]
    exact D.s_mem
  semisimple := D.semisimple
  dual_eq := by
    change {g | (g, D.projection 1) ∈ D.group} =
      connectedComponentIn {g | g ∈ (L.weilPullback D.projection.toMonoidHom).dual ∧
        D.s * g = g * D.s} 1
    rw [map_one, dual_weilPullback]
    exact D.dual_eq
  split := by
    refine ⟨((MonoidHom.fst _ _).comp D.group.subtype).prod (MonoidHom.id D.group),
      continuous_subtype_val.fst.prodMk continuous_id, ?_⟩
    intro x
    exact ⟨x.property, rfl⟩
  cocycle := D.cocycle ∘ D.projection
  isCocycle := D.isCocycle.weilPullback D.projection
  cohomologous := ⟨1, Subgroup.one_mem _, fun x _ => by simp⟩
  conj x hx := by
    apply Prod.ext
    · have h := congrArg Prod.fst (D.conj (x.1, D.projection x.2) hx)
      exact h
    · simp

/-- Every element of `𝓗` is visible in the pulled-back group. -/
theorem auxiliary_map :
    D.auxiliary.group.map (overWeilMap L.n D.projection.toMonoidHom) = D.group := by
  apply le_antisymm
  · rintro _ ⟨_, hx, rfl⟩
    exact hx
  · intro x hx
    exact ⟨(x.1, ⟨x, hx⟩), hx, rfl⟩

/-- The endoscopic dual group does not change. -/
theorem auxiliary_dual : D.auxiliary.dual = D.dual := by
  ext g
  change (g, D.projection 1) ∈ D.group ↔ (g, (1 : W)) ∈ D.group
  rw [map_one]

theorem auxiliary_s : D.auxiliary.s = D.s := rfl

/-- The group of the auxiliary datum, a subgroup of `GL_n(ℂ) × 𝓗`. -/
abbrev fiber : Subgroup (ComplexGL L.n × D.group) := D.auxiliary.group

/-- The normalizer condition can be tested on either group. -/
theorem normalize_iff (x : ComplexGL L.n) :
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D.group = D.group ↔
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) D.group x) • D.fiber = D.fiber := by
  let f := overWeilMap L.n D.projection.toMonoidHom
  let c := ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x)
  let c' := ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) D.group x)
  have compare (y : ComplexGL L.n × D.group) :
      y ∈ c' • D.fiber ↔ f y ∈ c • D.group := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    change f (c'⁻¹ • y) ∈ D.group ↔ _
    have hf : f (MonoidHom.inl (ComplexGL L.n) D.group x) =
        MonoidHom.inl (ComplexGL L.n) W x := rfl
    simp only [c, c', ← map_inv ConjAct.toConjAct, ConjAct.toConjAct_smul,
      map_mul, map_inv f, hf]
  constructor
  · intro h
    ext y
    exact (compare y).trans
      (show f y ∈ c • D.group ↔ f y ∈ D.group from by rw [show c • D.group = D.group from h])
  · intro h
    ext y
    obtain ⟨e, he⟩ := D.projection_surjective y.2
    have hy : f (y.1, e) = y := Prod.ext rfl he
    have hc := (compare (y.1, e)).symm
    rw [show c' • D.fiber = D.fiber from h] at hc
    exact hy ▸ (show f (y.1, e) ∈ c • D.group ↔ f (y.1, e) ∈ D.group from hc)

theorem mem_aut_iff (x : ComplexGL L.n) : x ∈ D.aut ↔ x ∈ D.auxiliary.aut := by
  change IsEquivalence D D x ↔ EndoscopicDatum.IsEquivalence D.auxiliary D.auxiliary x
  unfold IsEquivalence EndoscopicDatum.IsEquivalence
  rw [D.normalize_iff]
  rfl

/-- The automorphism groups agree. -/
theorem aut_eq : D.aut = D.auxiliary.aut := Subgroup.ext D.mem_aut_iff

/-- The inner part agrees. -/
theorem outKernel_eq : D.outKernel = D.auxiliary.outKernel := by
  ext x
  change (x ∈ D.aut ∧ ∃ h ∈ D.dual, ∀ y ∈ D.dual, x * y * x⁻¹ = h * y * h⁻¹) ↔ _
  rw [D.aut_eq]
  rfl

/-- `Out` is unchanged by the pullback. -/
def outEquiv : D.Out ≃* D.auxiliary.Out :=
  QuotientGroup.congr _ _ (MulEquiv.subgroupCongr D.aut_eq) (by
    rw [Subgroup.map_equiv_eq_comap_symm]
    ext x
    change x.val ∈ D.outKernel ↔ x.val ∈ D.auxiliary.outKernel
    rw [D.outKernel_eq])

theorem outEquiv_mk (x : D.aut) :
    D.outEquiv (QuotientGroup.mk x) =
      QuotientGroup.mk (⟨x.val, (D.mem_aut_iff x.val).mp x.property⟩ : D.auxiliary.aut) :=
  rfl

/-- Ellipticity is unchanged by the pullback. -/
theorem isElliptic_iff : D.IsElliptic ↔ D.auxiliary.IsElliptic := by
  have hset : {h : ComplexGL L.n | h ∈ D.dual ∧ ∀ x ∈ D.fiber,
      MonoidHom.inl (ComplexGL L.n) D.group h * x = x * MonoidHom.inl (ComplexGL L.n) D.group h} =
      {h | h ∈ D.dual ∧ ∀ x ∈ D.group,
        MonoidHom.inl (ComplexGL L.n) W h * x = x * MonoidHom.inl (ComplexGL L.n) W h} := by
    ext h
    constructor
    · rintro ⟨hk, hc⟩
      refine ⟨hk, fun x hx => ?_⟩
      have h1 : h * x.1 = x.1 * h := congrArg Prod.fst (hc (x.1, ⟨x, hx⟩) hx)
      exact Prod.ext h1 (by change (1 : W) * x.2 = x.2 * 1; rw [one_mul, mul_one])
    · rintro ⟨hk, hc⟩
      refine ⟨hk, fun x hx => ?_⟩
      have h1 : h * x.1 = x.1 * h := congrArg Prod.fst (hc (x.1, D.projection x.2) hx)
      exact Prod.ext h1 (by change (1 : D.group) * x.2 = x.2 * 1; rw [one_mul, mul_one])
  unfold IsElliptic EndoscopicDatum.IsElliptic
  rw [← hset]
  rfl

/-- Finiteness of `Out`, from the untwisted statement applied to the auxiliary datum. -/
theorem out_finite {W : Type} [Group W] [TopologicalSpace W] {L : MatrixLGroup W}
    (hOut : UntwistedOutFiniteStatement) (D : ExtensionDatum L) (hA : L.Algebraic)
    (hU : ∀ N : Subgroup L.dual, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) :
    Finite D.Out ∧ Nat.card D.Out ≤ L.n ^ L.n := by
  have hA' : (L.weilPullback D.projection.toMonoidHom).Algebraic := by
    unfold MatrixLGroup.Algebraic
    rw [dual_weilPullback]
    exact hA
  have hU' : ∀ N : Subgroup (L.weilPullback D.projection.toMonoidHom).dual, N.Normal →
      (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥ := by
    rw [dual_weilPullback]
    exact hU
  obtain ⟨hf, hc⟩ := hOut D.auxiliary hA' hU'
  refine ⟨Finite.of_equiv _ D.outEquiv.symm.toEquiv, ?_⟩
  rw [Nat.card_congr D.outEquiv.toEquiv]
  exact hc

/-! ## Split data -/

section Split

variable {a : W → ComplexGL L.n}

/-- For an endoscopic datum with a continuous section, the lifts of the elements of an open
subgroup act on `Ĥ` by inner automorphisms: the matrix part of the section is trivial on an
open subgroup. -/
theorem split_outer_open (hW : HasSmallOpenSubgroups W) (E : EndoscopicDatum L.untwisted a) :
    ∃ U : Subgroup W, IsOpen (U : Set W) ∧ ∀ x ∈ E.group, x.2 ∈ U →
      ∃ h, (h, (1 : W)) ∈ E.group ∧ ∀ y, (y, (1 : W)) ∈ E.group →
        x.1 * y * x.1⁻¹ = h * y * h⁻¹ := by
  obtain ⟨c, hcont, hc⟩ := E.split
  obtain ⟨U, hU, hker⟩ := exists_openSubgroup_le_ker hW ((MonoidHom.fst _ _).comp c)
    (continuous_fst.comp hcont)
  refine ⟨U, hU, fun x hx hxU => ⟨x.1, ?_, fun y _ => rfl⟩⟩
  have h1 : (c x.2).1 = 1 := MonoidHom.mem_ker.mp (hker hxU)
  have hm := E.group.mul_mem hx (E.group.inv_mem (hc x.2).1)
  have he : x * (c x.2)⁻¹ = (x.1, (1 : W)) := by
    ext
    · simp [h1]
    · simp [(hc x.2).2]
  rwa [he] at hm

/-- An endoscopic datum with a continuous section gives an extension datum, when the
neighbourhoods of the identity of `W` contain open subgroups. -/
def ofSplit (hW : HasSmallOpenSubgroups W) (E : EndoscopicDatum L.untwisted a) :
    ExtensionDatum L where
  group := E.group
  le := E.le
  isClosed := E.isClosed
  onto w := by
    obtain ⟨c, _, hc⟩ := E.split
    refine ⟨(c w).1, ?_⟩
    have he : ((c w).1, w) = c w := Prod.ext rfl (hc w).2.symm
    exact he.symm ▸ (hc w).1
  s := E.s
  s_mem := by
    have hs : E.s * (1 : ComplexGL L.untwisted.n)⁻¹ ∈ L.untwisted.dual := E.s_mem
    rw [inv_one, mul_one] at hs
    exact hs
  semisimple := E.semisimple
  dual_eq := E.dual_eq
  outer_open := split_outer_open hW E
  cocycle := E.cocycle
  isCocycle := E.isCocycle
  conj := E.conj

variable (hW : HasSmallOpenSubgroups W) (E : EndoscopicDatum L.untwisted a)

theorem ofSplit_group : (ofSplit hW E).group = E.group := rfl

theorem ofSplit_dual : (ofSplit hW E).dual = E.dual := rfl

theorem ofSplit_s : (ofSplit hW E).s = E.s := rfl

theorem ofSplit_cocycle : (ofSplit hW E).cocycle = E.cocycle := rfl

theorem ofSplit_aut : (ofSplit hW E).aut = E.aut := Subgroup.ext fun _ => Iff.rfl

theorem ofSplit_outKernel : (ofSplit hW E).outKernel = E.outKernel :=
  Subgroup.ext fun _ => Iff.rfl

/-- `Out` of a split datum is unchanged. -/
def splitOut : (ofSplit hW E).Out ≃* E.Out :=
  QuotientGroup.congr _ _ (MulEquiv.subgroupCongr (ofSplit_aut hW E))
    (by rw [Subgroup.map_equiv_eq_comap_symm]; ext; rfl)

theorem splitOut_mk (x : (ofSplit hW E).aut) :
    splitOut hW E (QuotientGroup.mk x) = QuotientGroup.mk (⟨x.val, x.property⟩ : E.aut) := rfl

theorem ofSplit_isElliptic_iff : (ofSplit hW E).IsElliptic ↔ E.IsElliptic := Iff.rfl

theorem ofSplit_isEquivalence_iff (E' : EndoscopicDatum L.untwisted a) (x : ComplexGL L.n) :
    IsEquivalence (ofSplit hW E) (ofSplit hW E') x ↔ E.IsEquivalence E' x := Iff.rfl

theorem ofSplit_equivalent_iff (E' : EndoscopicDatum L.untwisted a) :
    (ofSplit hW E).Equivalent (ofSplit hW E') ↔ E.Equivalent E' := Iff.rfl

end Split

/-- An extension datum with a continuous section is an endoscopic datum for its own
cocycle. -/
def toEndoscopicDatum (D : ExtensionDatum L)
    (hs : ∃ c : W →* ComplexGL L.n × W, Continuous c ∧ ∀ w, c w ∈ D.group ∧ (c w).2 = w) :
    EndoscopicDatum L.untwisted D.cocycle where
  group := D.group
  le := D.le
  isClosed := D.isClosed
  s := D.s
  s_mem := by
    change D.s * (1 : ComplexGL L.n)⁻¹ ∈ L.dual
    rw [inv_one, mul_one]
    exact D.s_mem
  semisimple := D.semisimple
  dual_eq := D.dual_eq
  split := hs
  cocycle := D.cocycle
  isCocycle := D.isCocycle
  cohomologous := ⟨1, (center L).one_mem, fun x _ => by simp⟩
  conj := D.conj

theorem ofSplit_toEndoscopicDatum (hW : HasSmallOpenSubgroups W) (D : ExtensionDatum L)
    (hs : ∃ c : W →* ComplexGL L.n × W, Continuous c ∧ ∀ w, c w ∈ D.group ∧ (c w).2 = w) :
    ofSplit hW (D.toEndoscopicDatum hs) = D := by
  cases D
  rfl

end ExtensionDatum

end Langlands.Stabilization.Elliptic
