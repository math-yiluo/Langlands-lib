import Langlands.Ngo.ToralTwist.MatrixDescent
import Langlands.Ngo.ToralTwist.FrameScheme

/-! # Transition matrices and invariant columns in linear frames -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.Scheme.Modules Langlands.Scheme.Modules.LineBundleFlatDescent
open scoped Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.Ngo.GradeDescent

variable {S : Scheme.{u}} {k : Type u} [Field k] {f : S ⟶ Spec (CommRingCat.of k)}
  {D : Type v} [Group D] {n : ℕ} {T W Z : Over S}
  {ρ : EtaleRightTorsor S D} {R : D →* GL (Fin n) k}

namespace Frames

variable (B : Frames f ρ R)

lemma ratio_exists (a b : T ⟶ Over.mk B.p) :
    ∃ A : Mat n T, ∀ {W : Over S} (g : W ⟶ T) (s : ρ.F.obj (op W)),
      matRes g A = (B.matrix s (g ≫ b))⁻¹ * B.matrix s (g ≫ a) := by
  refine (matrices f n).glue ρ (fun g s => (B.matrix s (g ≫ b))⁻¹ * B.matrix s (g ≫ a)) ?_ ?_
  · intro W Z g s h
    rw [Category.assoc, Category.assoc, B.nat, B.nat, matRes, map_mul, map_inv]
  · intro W g s d
    rw [B.change, B.change, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Change of basis from the first linear frame to the second. -/
def ratio (a b : T ⟶ Over.mk B.p) : Mat n T := (B.ratio_exists a b).choose

lemma ratio_res (a b : T ⟶ Over.mk B.p) (g : W ⟶ T) (s : ρ.F.obj (op W)) :
    matRes g (B.ratio a b) = (B.matrix s (g ≫ b))⁻¹ * B.matrix s (g ≫ a) :=
  (B.ratio_exists a b).choose_spec g s

lemma ratio_apply (a b : T ⟶ Over.mk B.p) (s : ρ.F.obj (op T)) :
    B.ratio a b = (B.matrix s b)⁻¹ * B.matrix s a := by
  simpa only [matRes_id, Category.id_comp] using B.ratio_res a b (𝟙 T) s

lemma ratio_nat (g : W ⟶ T) (a b : T ⟶ Over.mk B.p) :
    B.ratio (g ≫ a) (g ≫ b) = matRes g (B.ratio a b) := by
  apply (matrices f n).ext_on ρ
  intro Z h s
  rw [B.ratio_res _ _ h s, matRes_comp, B.ratio_res _ _ _ s, Category.assoc, Category.assoc]

lemma ratio_coc (a b c : T ⟶ Over.mk B.p) :
    B.ratio b c * B.ratio a b = B.ratio a c := by
  apply (matrices f n).ext_on ρ
  intro W g s
  rw [matRes, map_mul, ← matRes, ← matRes, B.ratio_res b c g s, B.ratio_res a b g s,
    B.ratio_res a c g s, mul_assoc, mul_inv_cancel_left]

variable {U V : Scheme.{u}}

def transitionMat (a b : U ⟶ B.X) (h : a ≫ B.p = b ≫ B.p) : GL (Fin n) Γ(U, ⊤) :=
  B.ratio (T := Over.mk (a ≫ B.p)) (Over.homMk a rfl) (Over.homMk b h.symm)

lemma transitionMat_eq (q : U ⟶ S) (a b : U ⟶ B.X) (ha : a ≫ B.p = q) (hb : b ≫ B.p = q) :
    B.transitionMat a b (ha.trans hb.symm) =
      B.ratio (T := Over.mk q) (Over.homMk a ha) (Over.homMk b hb) := by
  subst q
  rfl

def cocycle : Cocycle B.p n where
  mat := B.transitionMat
  nat {U V} g a b h _ := by
    let k : Over.mk ((g ≫ a) ≫ B.p) ⟶ Over.mk (a ≫ B.p) :=
      Over.homMk g (Category.assoc ..).symm
    exact B.ratio_nat k (Over.homMk a rfl) (Over.homMk b h.symm)
  coc {U} a b c h h' := by
    rw [B.transitionMat_eq (a ≫ B.p) b c h.symm (h.trans h').symm]
    exact B.ratio_coc (T := Over.mk (a ≫ B.p)) (Over.homMk a rfl)
      (Over.homMk b h.symm) (Over.homMk c (h.trans h').symm)

lemma cocycle_mat (a b : T ⟶ Over.mk B.p) :
    B.cocycle.mat a.left b.left (a.w.trans b.w.symm) = B.ratio a b := by
  exact B.transitionMat_eq T.hom a.left b.left a.w b.w

end Frames

/-- Column-valued functions in outer frames with a prescribed transformation law. -/
structure Coordinates (f : S ⟶ Spec (CommRingCat.of k)) (ρ : EtaleRightTorsor S D)
    (R : D →* GL (Fin n) k) (Y : Over S) where
  val {T : Over S} (s : ρ.F.obj (op T)) : (T ⟶ Y) → Col n T
  nat {T W : Over S} (g : W ⟶ T) (s : ρ.F.obj (op T)) (x : T ⟶ Y) :
    val (ρ.F.map g.op s) (g ≫ x) = colRes g (val s x)
  change {T : Over S} (s : ρ.F.obj (op T)) (d : D) (x : T ⟶ Y) :
    val (ρ.act s (LocallyConstant.const T.left d)) x = (scale f R T d⁻¹).val *ᵥ val s x

namespace Coordinates

variable {Y : Over S} (c : Coordinates f ρ R Y) (B : Frames f ρ R)

lemma column_exists (x : T ⟶ Y) (a : T ⟶ Over.mk B.p) :
    ∃ v : Col n T, ∀ {W : Over S} (g : W ⟶ T) (s : ρ.F.obj (op W)),
      colRes g v = ((B.matrix s (g ≫ a))⁻¹).val *ᵥ c.val s (g ≫ x) := by
  refine (columns f n).glue ρ
    (fun g s => ((B.matrix s (g ≫ a))⁻¹).val *ᵥ c.val s (g ≫ x)) ?_ ?_
  · intro W Z g s h
    rw [Category.assoc, Category.assoc, B.nat, c.nat, colRes_mulVec, matRes, map_inv]
  · intro W g s d
    rw [B.change, c.change, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel, mul_one]

/-- The invariant column in the specified linear frame. -/
def column (x : T ⟶ Y) (a : T ⟶ Over.mk B.p) : Col n T := (c.column_exists B x a).choose

lemma column_res (x : T ⟶ Y) (a : T ⟶ Over.mk B.p) (g : W ⟶ T) (s : ρ.F.obj (op W)) :
    colRes g (c.column B x a) = ((B.matrix s (g ≫ a))⁻¹).val *ᵥ c.val s (g ≫ x) :=
  (c.column_exists B x a).choose_spec g s

lemma column_lift (x : T ⟶ Y) (s : ρ.F.obj (op T)) : c.column B x (B.lift s) = c.val s x := by
  simpa only [colRes_id, Category.id_comp, B.matrix_lift, inv_one, Units.val_one,
    Matrix.one_mulVec] using c.column_res B x (B.lift s) (𝟙 T) s

lemma column_nat (g : W ⟶ T) (x : T ⟶ Y) (a : T ⟶ Over.mk B.p) :
    colRes g (c.column B x a) = c.column B (g ≫ x) (g ≫ a) := by
  apply (columns f n).ext_on ρ
  intro Z h s
  rw [colRes_comp, c.column_res B _ _ _ s, c.column_res B _ _ _ s, Category.assoc, Category.assoc]

lemma column_change (x : T ⟶ Y) (a b : T ⟶ Over.mk B.p) :
    (B.ratio a b).val *ᵥ c.column B x a = c.column B x b := by
  apply (columns f n).ext_on ρ
  intro W g s
  rw [colRes_mulVec, c.column_res B _ _ _ s, c.column_res B _ _ _ s, B.ratio_res _ _ _ s,
    Matrix.mulVec_mulVec, ← Units.val_mul, mul_assoc, mul_inv_cancel, mul_one]

variable {B} {M : S.Modules} (Q : Str B.cocycle.datum (𝟙 S) M)

lemma exists_section [M.IsQuasicoherent] :
    ∃ t : PulledSection M Y, ∀ {T : Over S} (x : T ⟶ Y) (a : T ⟶ Over.mk B.p),
      PulledSection.map M x t = Cocycle.sec Q a (c.column B x a) := by
  apply Cocycle.glue_sections B.p (fun x a => Cocycle.sec Q a (c.column B x a))
  intro T W x a g b
  rw [Cocycle.sec_natural, Cocycle.sec_change Q (g ≫ a) b, B.cocycle_mat]
  apply congrArg (Cocycle.sec Q b)
  rw [← c.column_change B (g ≫ x) (g ≫ a) b, ← c.column_nat]

end Coordinates

variable {Y : Over S} (c : Coordinates f ρ R Y)

/-- The descended module of one degree together with its universal section on `Y`. -/
structure Piece where
  B : Frames f ρ R
  M : S.Modules
  Q : Str B.cocycle.datum (𝟙 S) M
  universal : PulledSection M Y
  agrees {T : Over S} (x : T ⟶ Y) (s : ρ.F.obj (op T)) :
    PulledSection.map M x universal = Cocycle.sec Q (B.lift s) (c.val s x)

lemma piece_exists : Nonempty (Piece c) := by
  obtain ⟨B⟩ := frames_exist f ρ R
  obtain ⟨M, hM, ⟨Q⟩⟩ := B.cocycle.effective
  obtain ⟨t, ht⟩ := c.exists_section Q
  refine ⟨⟨B, M, Q, t, ?_⟩⟩
  intro T x s
  rw [ht x (B.lift s), c.column_lift]

namespace Piece

variable {c} (P : Piece c)

lemma rank : IsLocallyFreeOfRank P.M n := Cocycle.rank P.Q

/-- To compare sections it suffices to compare them after passage to all
outer frames. First work on the linear frame cover, then use the same
assertion for the represented functor of columns. -/
lemma ext_on {u v : PulledSection P.M T}
    (h : ∀ {W : Over S} (g : W ⟶ T) (_ : ρ.F.obj (op W)),
      PulledSection.map P.M g u = PulledSection.map P.M g v) : u = v := by
  apply Cocycle.sections_ext P.B.p
  intro W g a
  obtain ⟨x, hx⟩ := (Cocycle.sec P.Q a).surjective (PulledSection.map P.M g u)
  obtain ⟨y, hy⟩ := (Cocycle.sec P.Q a).surjective (PulledSection.map P.M g v)
  rw [← hx, ← hy]
  apply congrArg (Cocycle.sec P.Q a)
  apply (columns f n).ext_on ρ
  intro Z b s
  apply (Cocycle.sec P.Q (b ≫ a)).injective
  have e := h (b ≫ g) s
  rw [← Cocycle.map_comp, ← Cocycle.map_comp, ← hx, ← hy, Cocycle.sec_natural,
    Cocycle.sec_natural] at e
  exact e

end Piece

section Family

variable {J : Type u} {N : J → ℕ} {r : ∀ j, D →* GL (Fin (N j)) k}
  {d : ∀ j, Coordinates f ρ (r j) Y} (L : ∀ j, Piece (d j))

/-- Evaluate the universal sections of a family of degrees. -/
def evaluate (T : Over S) (x : T ⟶ Y) (j : J) : PulledSection (L j).M T :=
  PulledSection.map (L j).M x (L j).universal

lemma evaluate_nat (g : W ⟶ T) (x : T ⟶ Y) (j : J) :
    evaluate L W (g ≫ x) j = PulledSection.map (L j).M g (evaluate L T x j) :=
  (Cocycle.map_comp _ _ _ _).symm

/-- Bijectivity in frames implies bijectivity on arbitrary tests. -/
lemma evaluate_bijective (h : ∀ {W : Over S}, ρ.F.obj (op W) → Function.Bijective (evaluate L W))
    (T : Over S) : Function.Bijective (evaluate L T) := by
  constructor
  · intro x y hxy
    apply framed_ext ρ
    intro W g s
    apply (h s).injective
    funext j
    rw [evaluate_nat, evaluate_nat, hxy]
  · intro v
    have hh {W : Over S} (g : W ⟶ T) (s : ρ.F.obj (op W)) :
        ∃ x : W ⟶ Y, evaluate L W x = fun j => PulledSection.map (L j).M g (v j) :=
      (h s).surjective _
    let m : Formula ρ T Y :=
      { val := fun g s => (hh g s).choose
        nat := by
          intro W Z g s b
          apply (h (ρ.F.map b.op s)).injective
          funext j
          rw [evaluate_nat, (hh g s).choose_spec, (hh (b ≫ g) (ρ.F.map b.op s)).choose_spec, Cocycle.map_comp]
        change := by intros; rfl }
    obtain ⟨x, hx, -⟩ := m.existsUnique
    refine ⟨x, ?_⟩
    funext j
    apply (L j).ext_on
    intro W g s
    rw [← evaluate_nat, hx g s]
    exact congrFun (hh g s).choose_spec j

end Family

end Langlands.Ngo.GradeDescent
