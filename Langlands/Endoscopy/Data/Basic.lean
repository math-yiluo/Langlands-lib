import Langlands.Endoscopy.Generic.Parameter

/-! # Endoscopic data in the matrix model of the L-group

Endoscopic data for a triple `(G, G̃, a)` after Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.1.5, equivalently Kottwitz–Shelstad, *Foundations of
twisted endoscopy*, §2.1, on the dual side. The L-group `ᴸG = Ĝ ⋊ W` is given by its matrix
model `Langlands.Endoscopy.Generic.MatrixLGroup`, and the twisted space `Ĝθ̂` by a matrix
`twist` normalizing the L-group. Standard endoscopy is the case `twist = 1`, `a = 1`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data

open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic
open scoped Pointwise

universe u

section Matrix

variable {W : Type u} [Group W]

/-- The centre `Z(Ĝ)` of the dual group in the matrix model. -/
def center (L : MatrixLGroup W) : Subgroup (ComplexGL L.n) :=
  L.dual ⊓ Subgroup.centralizer (L.dual : Set (ComplexGL L.n))

/-- A continuous 1-cocycle of `W` in `Z(Ĝ)`. The action of `w ∈ W` on `Z(Ĝ)` is conjugation by
any element of the L-group over `w`; in the matrix model this is conjugation by its matrix
coordinate. -/
def IsCocycle [TopologicalSpace W] (L : MatrixLGroup W) (a : W → ComplexGL L.n) : Prop :=
  Continuous a ∧ (∀ w, a w ∈ center L) ∧
    ∀ x ∈ L.group, ∀ w : W, a (x.2 * w) = a x.2 * (x.1 * a w * x.1⁻¹)

/-- Two functions `W → Z(Ĝ)` differ by the coboundary `w ↦ z · w(z)⁻¹` of some `z ∈ Z(Ĝ)`. -/
def Cohomologous (L : MatrixLGroup W) (a a' : W → ComplexGL L.n) : Prop :=
  ∃ z ∈ center L, ∀ x ∈ L.group, a' x.2 = a x.2 * (z * (x.1 * z⁻¹ * x.1⁻¹))

end Matrix

/-- A matrix model of the L-group `ᴸG` together with a matrix `twist` realizing the dual
automorphism `θ̂`: conjugation by `(twist, 1)` preserves the L-group. The twisted dual space
`Ĝθ̂` is the coset `Ĝ · twist`. -/
structure TwistedMatrixLGroup (W : Type u) [Group W] extends MatrixLGroup W where
  twist : ComplexGL n
  twist_conj : ∀ x ∈ group, (twist, (1 : W)) * x * (twist, (1 : W))⁻¹ ∈ group
  twist_conj_inv : ∀ x ∈ group, (twist, (1 : W))⁻¹ * x * (twist, (1 : W)) ∈ group

/-- The untwisted datum `θ̂ = 1` attached to a matrix L-group. -/
def _root_.Langlands.Endoscopy.Generic.MatrixLGroup.untwisted {W : Type u} [Group W]
    (L : MatrixLGroup W) : TwistedMatrixLGroup W where
  toMatrixLGroup := L
  twist := 1
  twist_conj x hx := by simpa [← Prod.one_eq_mk] using hx
  twist_conj_inv x hx := by simpa [← Prod.one_eq_mk] using hx

variable {W : Type u} [Group W] [TopologicalSpace W]

/-- Endoscopic data `(G', 𝒢', s̃)` for `(G, G̃, a)` (Mœglin–Waldspurger I.1.5; Kottwitz–Shelstad
(2.1.1)–(2.1.4)), on the dual side. Here `a` is a 1-cocycle representing the class
`a ∈ H¹(W_F, Z(Ĝ))`, the group `group` is `𝒢' ⊆ ᴸG` and `s` is `s̃ ∈ Ĝθ̂`. The quasi-split
group `G'` is determined up to `F`-isomorphism by `𝒢'` and is not part of this structure. -/
structure EndoscopicDatum (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n) where
  /-- The subgroup `𝒢'` of the L-group. -/
  group : Subgroup (ComplexGL L.n × W)
  le : group ≤ L.group
  /-- `𝒢'` is closed in `ᴸG`. -/
  isClosed : IsClosed {x : L.group | (x : ComplexGL L.n × W) ∈ group}
  /-- The element `s̃` of the twisted dual space `Ĝθ̂`. -/
  s : ComplexGL L.n
  s_mem : s * L.twist⁻¹ ∈ L.dual
  semisimple : Module.End.IsSemisimple (Matrix.toLin' s.val)
  /-- `𝒢' ∩ Ĝ` is the identity component of the centralizer of `s̃` in `Ĝ`. -/
  dual_eq : {g | MonoidHom.inl (ComplexGL L.n) W g ∈ group} =
    connectedComponentIn {g | g ∈ L.dual ∧ s * g = g * s} 1
  /-- `𝒢' → W` admits a continuous homomorphic section. -/
  split : ∃ c : W →* ComplexGL L.n × W, Continuous c ∧ ∀ w, c w ∈ group ∧ (c w).2 = w
  /-- The cocycle `a'` of the condition `ad s̃ (g, w) = (a'(w) g, w)`. -/
  cocycle : W → ComplexGL L.n
  isCocycle : IsCocycle L.toMatrixLGroup cocycle
  cohomologous : Cohomologous L.toMatrixLGroup a cocycle
  conj : ∀ x ∈ group, (s, (1 : W)) * x * (s, (1 : W))⁻¹ = (cocycle x.2, (1 : W)) * x

/-- Standard endoscopic data for `G` (Kottwitz–Shelstad §2.1, the case `θ = id`, `a = 1`): the
endoscopic data for the untwisted datum `MatrixLGroup.untwisted` and the trivial cocycle. -/
abbrev StandardEndoscopicDatum (L : MatrixLGroup W) : Type u :=
  EndoscopicDatum L.untwisted (1 : W → ComplexGL L.n)

namespace EndoscopicDatum

variable {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}

/-- The dual group `Ĝ' = 𝒢' ∩ Ĝ`. -/
def dual (D : EndoscopicDatum L a) : Subgroup (ComplexGL L.n) :=
  D.group.comap (MonoidHom.inl (ComplexGL L.n) W)

/-- An equivalence from `D₁` to `D₂` (Mœglin–Waldspurger I.1.5; Kottwitz–Shelstad (2.1.5),
(2.1.6)): an element `x ∈ Ĝ` with `x 𝒢'₁ x⁻¹ = 𝒢'₂` and `x s̃₁ x⁻¹ ∈ Z(Ĝ) s̃₂`. -/
def IsEquivalence (D₁ D₂ : EndoscopicDatum L a) (x : ComplexGL L.n) : Prop :=
  x ∈ L.dual ∧ ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D₁.group = D₂.group ∧
    ∃ z ∈ center L.toMatrixLGroup, x * D₁.s * x⁻¹ = z * D₂.s

/-- Two endoscopic data are equivalent. -/
def Equivalent (D₁ D₂ : EndoscopicDatum L a) : Prop :=
  ∃ x, IsEquivalence D₁ D₂ x

variable (D : EndoscopicDatum L a)

/-- The automorphism group `Aut(G')` of the datum: the self-equivalences, a subgroup of `Ĝ`. -/
def aut : Subgroup (ComplexGL L.n) where
  carrier := {x | IsEquivalence D D x}
  one_mem' := by
    refine ⟨L.dual.one_mem, by rw [map_one, map_one, one_smul], 1, (center L.toMatrixLGroup).one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨hx, hxG, zx, hzx, hxs⟩ ⟨hy, hyG, zy, hzy, hys⟩
    refine ⟨L.dual.mul_mem hx hy, ?_, zy * zx, (center L.toMatrixLGroup).mul_mem hzy hzx, ?_⟩
    · rw [map_mul, map_mul, mul_smul, hyG, hxG]
    · have hc : x * zy = zy * x := Subgroup.mem_centralizer_iff.mp hzy.2 x hx
      calc x * y * D.s * (x * y)⁻¹ = x * (y * D.s * y⁻¹) * x⁻¹ := by group
        _ = x * zy * D.s * x⁻¹ := by rw [hys]; group
        _ = zy * (x * D.s * x⁻¹) := by rw [hc]; group
        _ = zy * zx * D.s := by rw [hxs]; group
  inv_mem' := by
    rintro x ⟨hx, hxG, zx, hzx, hxs⟩
    refine ⟨L.dual.inv_mem hx, ?_, zx⁻¹, (center L.toMatrixLGroup).inv_mem hzx, ?_⟩
    · rw [map_inv, map_inv, inv_smul_eq_iff, hxG]
    · have hc : x⁻¹ * zx = zx * x⁻¹ :=
        Subgroup.mem_centralizer_iff.mp hzx.2 x⁻¹ (L.dual.inv_mem hx)
      calc x⁻¹ * D.s * x⁻¹⁻¹ = zx⁻¹ * (zx * x⁻¹ * D.s * x) := by group
        _ = zx⁻¹ * (x⁻¹ * (zx * D.s) * x) := by rw [← hc]; group
        _ = zx⁻¹ * D.s := by rw [← hxs]; group

variable {D}

/-- Elements of `Aut(G')` normalize `Ĝ'`. -/
theorem conj_mem_dual {x g : ComplexGL L.n} (hx : x ∈ D.aut) (hg : g ∈ D.dual) :
    x * g * x⁻¹ ∈ D.dual := by
  have h := Subgroup.smul_mem_pointwise_smul (MonoidHom.inl (ComplexGL L.n) W g)
    (ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x)) D.group hg
  rw [hx.2.1, ConjAct.toConjAct_smul, ← map_inv, ← map_mul, ← map_mul] at h
  exact h

variable (D)

/-- The automorphisms of the datum that act on `Ĝ'` by an inner automorphism of `Ĝ'`. They are
the automorphisms whose dual outer automorphism `α_x` of `G'` is trivial, so that the quotient
of `Aut(G')` by this subgroup is the group `Out(G')` of Mœglin–Waldspurger I.1.5 (the image of
Kottwitz–Shelstad (2.1.8)). -/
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

/-- The group `Out(G')` of outer automorphisms of the datum (Mœglin–Waldspurger I.1.5;
Kottwitz–Shelstad §2.1, the image of (2.1.8)). -/
abbrev Out : Type := D.aut ⧸ D.outKernel.subgroupOf D.aut

/-- The datum is elliptic (Kottwitz–Shelstad §2.1): the identity component of
`Z(Ĝ')^Γ`, the elements of `Ĝ'` centralizing `𝒢'`, lies in `Z(Ĝ)`. -/
def IsElliptic : Prop :=
  connectedComponentIn {h | h ∈ D.dual ∧ ∀ x ∈ D.group,
      MonoidHom.inl (ComplexGL L.n) W h * x = x * MonoidHom.inl (ComplexGL L.n) W h} 1 ⊆
    (center L.toMatrixLGroup : Set (ComplexGL L.n))

end EndoscopicDatum

end Langlands.Endoscopy.Data
