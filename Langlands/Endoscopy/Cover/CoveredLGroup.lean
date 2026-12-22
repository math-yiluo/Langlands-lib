import Langlands.Endoscopy.Cover.Torus
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Central cocycle twists of the ordinary L-group -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality
open GroupScheme.AlgebraicFundamentalGroup

universe u v r s

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {W : Type v} [Group W] [TopologicalSpace W]
  {D : Type r} {E : Type s} [Group D] [Group E] [TopologicalSpace D] [TopologicalSpace E]

/-- The part of a pinned ordinary L-group used in (2.6.1). The action on
its centre agrees with that on the characters of the fundamental group. -/
structure DualExtension (ρ : Representation ℤ Γ M) (q : W →ₜ* Γ)
    (S : GroupExtension D E W) where
  exact : TopologicalGroup.IsSES S.inl S.rightHom
  splitting : W →ₜ* E
  proj_split : ∀ w, S.rightHom (splitting w) = w
  center : AnalyticDual ρ →ₜ* D
  embedding : Topology.IsEmbedding center
  range_center : center.toMonoidHom.range = Subgroup.center D
  action : ∀ (e : E) (z : AnalyticDual ρ),
    e * S.inl (center z) = S.inl (center (q (S.rightHom e) • z)) * e

variable {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ} {S : GroupExtension D E W}
  (A : DualExtension ρ q S) (t : TwoCocycle ρ)

/-- The twisted group has the underlying space of the ordinary L-group.
Its multiplication is twisted on the left by the central two-cocycle. -/
@[ext] structure CoveredLGroup (A : DualExtension ρ q S) (t : TwoCocycle ρ) where
  val : E

namespace CoveredLGroup

/-- Include the centre in the ordinary L-group. -/
abbrev κ : AnalyticDual ρ →* E := S.inl.comp A.center.toMonoidHom

@[simp] theorem proj_κ (z : AnalyticDual ρ) : S.rightHom (κ A z) = 1 :=
  S.rightHom_inl _

/-- The factor set in the coordinates of the dual centre. -/
abbrev factor (q : W →ₜ* Γ) (t : TwoCocycle ρ) (w v : W) : AnalyticDual ρ :=
  lCocycle t (q w, q v)

@[simp] theorem factor_one (w : W) : factor q t 1 w = 1 := by simp [factor]
@[simp] theorem one_factor (w : W) : factor q t w 1 = 1 := by simp [factor]

theorem factor_assoc (a b c : W) :
    factor q t (a*b) c * factor q t a b = factor q t a (b*c) * (q a • factor q t b c) := by
  simp only [factor, map_mul]
  exact ((lCocycle t).cocycle (q a) (q b) (q c)).trans (mul_comm _ _)

instance : One (CoveredLGroup A t) := ⟨⟨1⟩⟩
instance : Mul (CoveredLGroup A t) :=
  ⟨fun x y => ⟨κ A (factor q t (S.rightHom x.val) (S.rightHom y.val)) * (x.val * y.val)⟩⟩
instance : Inv (CoveredLGroup A t) :=
  ⟨fun x => ⟨(κ A (factor q t (S.rightHom x.val)⁻¹ (S.rightHom x.val)))⁻¹ * x.val⁻¹⟩⟩

@[simp] theorem val_one : (1 : CoveredLGroup A t).val = 1 := rfl

theorem val_mul (x y : CoveredLGroup A t) : (x * y).val =
    κ A (factor q t (S.rightHom x.val) (S.rightHom y.val)) * (x.val * y.val) := rfl

theorem val_inv (x : CoveredLGroup A t) : (x⁻¹).val =
    (κ A (factor q t (S.rightHom x.val)⁻¹ (S.rightHom x.val)))⁻¹ * x.val⁻¹ := rfl

instance : Group (CoveredLGroup A t) where
  one_mul x := by ext; simp [val_mul]
  mul_one x := by ext; simp [val_mul]
  inv_mul_cancel x := by
    apply CoveredLGroup.ext
    simp only [val_mul, val_inv, map_mul, map_inv, proj_κ, inv_one, one_mul, val_one]
    group
  mul_assoc x y z := by
    apply CoveredLGroup.ext
    have hc (a : E) (u : AnalyticDual ρ) : a * κ A u = κ A (q (S.rightHom a) • u) * a :=
      A.action a u
    simp only [val_mul, map_mul, proj_κ, one_mul]
    rw [← mul_assoc x.val, hc]
    simp only [mul_assoc]
    rw [← mul_assoc, ← map_mul, factor_assoc, map_mul, mul_assoc]

instance : TopologicalSpace (CoveredLGroup A t) := TopologicalSpace.induced val inferInstance

/-- Identification of underlying spaces. -/
def forget : CoveredLGroup A t ≃ₜ E where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- The original dual group inside the twist. -/
def inl : D →* CoveredLGroup A t where
  toFun d := ⟨S.inl d⟩
  map_one' := CoveredLGroup.ext (map_one _)
  map_mul' a b := by
    apply CoveredLGroup.ext
    change S.inl (a*b) = (mk (S.inl a) * mk (S.inl b) : CoveredLGroup A t).val
    simp [val_mul, S.rightHom_inl]

/-- Projection to the Galois group or the parameter source. -/
def projection : CoveredLGroup A t →* W where
  toFun x := S.rightHom x.val
  map_one' := map_one _
  map_mul' a b := by simp only [val_mul, map_mul, proj_κ, one_mul]

/-- The section of the ordinary L-group considered in the twisted group. -/
def lift (w : W) : CoveredLGroup A t := ⟨A.splitting w⟩

/-- The cochain identity for a map from the twist by `t` to the twist by `u`. -/
def IsTransition (q : W →ₜ* Γ) (t u : TwoCocycle ρ) (c : C(W, AnalyticDual ρ)) : Prop :=
  ∀ w v, c (w*v) * factor q t w v = factor q u w v * (c w * (q w • c v))

/-- The exact extension, the displayed section with its factor set,
and the comparison for a change of central cocycle. -/
def Law : Prop :=
  IsTopologicalGroup (CoveredLGroup A t) ∧
  TopologicalGroup.IsSES (inl A t) (projection A t) ∧
  Continuous (lift A t) ∧ (∀ w, projection A t (lift A t w) = w) ∧
  (∀ w v, lift A t w * lift A t v =
    inl A t (A.center (factor q t w v)) * lift A t (w*v)) ∧
  ∀ (u : TwoCocycle ρ) (c : C(W, AnalyticDual ρ)), IsTransition q t u c →
    ∃! e : CoveredLGroup A t ≃ₜ* CoveredLGroup A u,
      (∀ x, (e x).val = κ A (c (projection A t x)) * x.val) ∧
      (∀ d, e (inl A t d) = inl A u d) ∧
      ∀ x, projection A u (e x) = projection A t x

end CoveredLGroup

/-- Kaletha (2.6.1) and the central case of (2.6.3), for both the Galois
and Weil forms, with the ordinary dual group and its action supplied. -/
def CoveredLGroupStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] [IsSepClosure k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsQuasiSplit G),
    let ρ := fundamentalGroupGalois k G K hG.isConnectedReductive
    (∀ (n : ℕ) [NeZero n] (x : PseudoFundamental k K G hG.isConnectedReductive →ₜ*
        rootsOfUnity n ℂ), (∃! t, Represents ρ x t) ∧
        ∀ t, Represents ρ x t → t ^ n = 1) ∧
    ∀ (W : Type v) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      (q : W →ₜ* (K ≃ₐ[k] K)) (D : Type r) (E : Type s) [Group D] [Group E]
      [TopologicalSpace D] [TopologicalSpace E] [IsTopologicalGroup D] [IsTopologicalGroup E]
      (S : GroupExtension D E W) (A : DualExtension ρ q S) (t : TwoCocycle ρ),
      CoveredLGroup.Law A t

end Langlands.Endoscopy.Cover
