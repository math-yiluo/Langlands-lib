import Langlands.Stabilization.Global.HeckeSpectralImage
import Langlands.BaseChange.TwistedCharacter.SemisimpleMatrixConjugacy
import Langlands.Endoscopy.Parameter.GlobalGLLocalization

/-! # Separation of the general linear Frobenius orbits -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
open scoped Classical NumberField
open Filter Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Stabilization.Global
open HeckeSpectrum
namespace HeckeFrobeniusBlocks

variable {n m : ℕ}

/-- Inclusion of a coordinate summand, in the given ordering. -/
def cols (j : Fin n ↪ Fin m) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i k => if i = j k then 1 else 0

theorem right_cols (j : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ)
    (i : Fin m) (k : Fin n) : (A * cols j) i k = A i (j k) := by
  simp [Matrix.mul_apply, cols]

theorem left_cols (j : Fin n ↪ Fin m) (A : Matrix (Fin n) (Fin n) ℂ)
    (i k : Fin n) : (cols j * A) (j i) k = A i k := by
  simp [Matrix.mul_apply, cols]

theorem block (j : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (h : A * cols j = cols j * B) :
    A.submatrix j j = B := by
  ext i k
  exact (right_cols j A (j i) k).symm.trans ((congrArg (fun C => C (j i) k) h).trans
    (left_cols j B i k))

/-- Intertwining with the inclusion realizes the block as a restriction. -/
theorem semisimple_block (j : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ)
    (B : Matrix (Fin n) (Fin n) ℂ) (h : A * cols j = cols j * B)
    (hs : Module.End.IsSemisimple A.toLin') : Module.End.IsSemisimple B.toLin' := by
  let u := (cols j).toLin'
  have hu (x : Fin n → ℂ) (k : Fin n) : u x (j k) = x k := by
    simp [u, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, cols]
  have hi : Function.Injective u := fun x y he => funext fun k =>
    (hu x k).symm.trans ((congrFun he (j k)).trans (hu y k))
  have eq : A.toLin' ∘ₗ u = u ∘ₗ B.toLin' := by
    simpa only [Matrix.toLin'_mul] using congrArg Matrix.toLin' h
  have hr : LinearMap.range u ∈ Module.End.invtSubmodule A.toLin' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨B.toLin' x, (LinearMap.congr_fun eq x).symm⟩
  let e := LinearEquiv.ofInjective u hi
  refine (e.isSemisimple_iff B.toLin' _ ?_).mpr (hs.restrict hr)
  exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun eq x).symm

variable {L : MatrixLGroup UnramifiedWeil}

/-- Equality of the polynomials of the return maps gives a change of basis
on the distinguished summand. Multiplicities of eigenvalues are unrestricted. -/
theorem change (j : Fin n ↪ Fin L.n) (d : ℕ) (x y : FrobeniusLift L)
    (a b : ComplexGL n) (ha : x.val.val ^ d * cols j = cols j * a.val)
    (hb : y.val.val ^ d * cols j = cols j * b.val)
    (hp : ((x.val.val ^ d).submatrix j j).charpoly = ((y.val.val ^ d).submatrix j j).charpoly) :
    ∃ g : ComplexGL n, g * a = b * g := by
  have sx := semisimple_block j _ _ ha (by rw [Matrix.toLin'_pow]; exact x.property.2.pow d)
  have sy := semisimple_block j _ _ hb (by rw [Matrix.toLin'_pow]; exact y.property.2.pow d)
  rw [block j _ _ ha, block j _ _ hb] at hp
  obtain ⟨g, hg⟩ := BaseChange.semisimpleMatrix_conj_of_charpoly_eq (a := a) (b := b) sx sy hp
  exact ⟨g⁻¹, by rw [← hg, mul_inv_cancel_right]⟩

/-- A cycle of length one is recorded twice with the same inclusion. For a
cycle of length two the arrows are written in the two opposite directions. -/
def Arrows (j k : Fin n ↪ Fin L.n) (x : FrobeniusLift L) : Prop :=
  ∃ a b : ComplexGL n, x.val.val * cols j = cols k * a.val ∧
    x.val.val * cols k = cols j * b.val

theorem cycle (j k : Fin n ↪ Fin L.n) (d : ℕ) (hd : (d = 1 ∧ k = j) ∨ d = 2)
    (x y : FrobeniusLift L) (hx : Arrows j k x) (hy : Arrows j k y)
    (hp : ((x.val.val ^ d).submatrix j j).charpoly = ((y.val.val ^ d).submatrix j j).charpoly) :
    ∃ g h : ComplexGL n, (d = 1 → h = g) ∧
      ∀ z : ComplexGL L.n, z.val * cols j = cols j * g.val → z.val * cols k = cols k * h.val →
        (z * x.val).val * cols j = (y.val * z).val * cols j ∧
        (z * x.val).val * cols k = (y.val * z).val * cols k := by
  obtain ⟨a, b, ha, hb⟩ := hx
  obtain ⟨c, e, hc, he⟩ := hy
  rcases hd with ⟨rfl, rfl⟩ | rfl
  · obtain ⟨g, hg⟩ := change k 1 x y a c (by simpa using ha) (by simpa using hc) hp
    refine ⟨g, g, fun _ => rfl, fun z hz _ => ?_⟩
    have h := congrArg Units.val hg
    simp only [Units.val_mul] at h ⊢
    rw [Matrix.mul_assoc, ha, ← Matrix.mul_assoc, hz, Matrix.mul_assoc, h,
      Matrix.mul_assoc y.val.val, hz, ← Matrix.mul_assoc y.val.val, hc, Matrix.mul_assoc]
    exact ⟨rfl, rfl⟩
  · obtain ⟨g, hg⟩ := change j 2 x y (b * a) (e * c)
      (by rw [pow_two, Matrix.mul_assoc, ha, ← Matrix.mul_assoc, hb, Units.val_mul, Matrix.mul_assoc])
      (by rw [pow_two, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, he, Units.val_mul, Matrix.mul_assoc]) hp
    let h := c * g * a⁻¹
    have h₁ : h * a = c * g := inv_mul_cancel_right _ _
    have h₂ : g * b = e * h := by
      apply mul_right_cancel (b := a)
      rw [mul_assoc, hg, mul_assoc e h, h₁, mul_assoc]
    refine ⟨g, h, by simp, fun z hz hz' => ?_⟩
    have H₁ := congrArg Units.val h₁
    have H₂ := congrArg Units.val h₂
    simp only [Units.val_mul] at H₁ H₂ ⊢
    constructor
    · rw [Matrix.mul_assoc, ha, ← Matrix.mul_assoc, hz', Matrix.mul_assoc, H₁,
        Matrix.mul_assoc y.val.val, hz, ← Matrix.mul_assoc y.val.val, hc, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, hz, Matrix.mul_assoc, H₂,
        Matrix.mul_assoc y.val.val, hz', ← Matrix.mul_assoc y.val.val, he, Matrix.mul_assoc]

universe u
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
  [Algebra F E] {A : CuspidalData.{u}} {X : HeckeStage F}
  (Φ : HeckeParameter X E A n) {v : FinitePlace F}

/-- The coordinate cycles of the ordinary standard representation or of
restriction of scalars from a quadratic extension at a good place. The dual
group contains independent changes of coordinates on the summands. -/
structure Cycles (hv : v ∉ X.U.bad) where
  other : FinitePlacesAbove E v → Fin n ↪ Fin (X.U.L v).n
  length : ∀ w : FinitePlacesAbove E v, (w.val.asIdeal.inertiaDeg (𝓞 F) = 1 ∧ other w = Φ.std.index v hv w) ∨
    w.val.asIdeal.inertiaDeg (𝓞 F) = 2
  faithful : ∀ z : (X.U.L v).dual, (∀ w,
    z.val.val * cols (Φ.std.index v hv w) = cols (Φ.std.index v hv w) ∧
    z.val.val * cols (other w) = cols (other w)) → z.val = 1
  arrows : ∀ (w : FinitePlacesAbove E v) (x : FrobeniusLift (X.U.L v).toMatrixLGroup), Arrows (Φ.std.index v hv w) (other w) x
  diagonal : ∀ g h : FinitePlacesAbove E v → ComplexGL n,
    (∀ w : FinitePlacesAbove E v, w.val.asIdeal.inertiaDeg (𝓞 F) = 1 → h w = g w) →
    ∃ z : (X.U.L v).dual, ∀ w,
      z.val.val * cols (Φ.std.index v hv w) = cols (Φ.std.index v hv w) * (g w).val ∧
      z.val.val * cols (other w) = cols (other w) * (h w).val

variable {Φ} {hv : v ∉ X.U.bad}

theorem cancels (j : Fin n ↪ Fin m) (a b : ComplexGL m)
    (h : a.val * cols j = b.val * cols j) : (b⁻¹ * a).val * cols j = cols j := by
  rw [Units.val_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

theorem Cycles.separates (C : Cycles Φ hv) (x y : FrobeniusLift (X.U.L v).toMatrixLGroup)
    (hp : ∀ w : FinitePlacesAbove E v,
      let j := Φ.std.index v hv w
      let d := w.val.asIdeal.inertiaDeg (𝓞 F)
      ((x.val.val ^ d).submatrix j j).charpoly = ((y.val.val ^ d).submatrix j j).charpoly) :
    Quotient.mk (frobeniusConjugacy _) x = Quotient.mk _ y := by
  choose g h H using fun w => cycle _ _ _ (C.length w) x y (C.arrows w x) (C.arrows w y) (hp w)
  obtain ⟨z, hz⟩ := C.diagonal g h (fun w => (H w).1)
  refine Quotient.sound (show ∃ z : (X.U.L v).dual, z.val * x.val = y.val * z.val from ⟨z, ?_⟩)
  have hz₁ : (z.val, (1 : UnramifiedWeil)) ∈ (X.U.L v).group := z.property
  have hm : (y.val * z.val)⁻¹ * (z.val * x.val) ∈ (X.U.L v).dual := by
    change ((y.val * z.val)⁻¹ * (z.val * x.val), (1 : UnramifiedWeil)) ∈ (X.U.L v).group
    have ht := (X.U.L v).group.mul_mem
        ((X.U.L v).group.inv_mem ((X.U.L v).group.mul_mem y.property.1 hz₁))
        ((X.U.L v).group.mul_mem hz₁ x.property.1)
    change ((y.val * z.val)⁻¹ * (z.val * x.val), (frobenius * 1)⁻¹ * (1 * frobenius)) ∈
      (X.U.L v).group at ht
    simpa only [mul_one, one_mul, inv_mul_cancel] using ht
  refine (inv_mul_eq_one.mp (C.faithful ⟨_, hm⟩ ?_)).symm
  intro w
  have hh := (H w).2 z.val (hz w).1 (hz w).2
  exact ⟨cancels _ _ _ hh.1, cancels _ _ _ hh.2⟩

theorem separates (H : ∀ᶠ v in cofinite, ∀ hv : v ∉ X.U.bad, Nonempty (Cycles Φ hv)) :
    Φ.Separates := by
  filter_upwards [H] with v hv ho
  exact (hv ho).some.separates

variable (Φ)

/-- A local polynomial formula independent of the choice of representative. -/
def AtPlace (hv : v ∉ X.U.bad) (c : FrobeniusClass (X.U.L v).toMatrixLGroup)
    (s : FormalSum A.Class) : Prop :=
  ∀ w : FinitePlacesAbove E v, (∀ b ∈ s, b.label ∈ Φ.unramified w.val b.m) ∧
    ∀ x : FrobeniusLift (X.U.L v).toMatrixLGroup, Quotient.mk _ x = c →
      let j := Φ.std.index v hv w
      ((x.val.val ^ w.val.asIdeal.inertiaDeg (𝓞 F)).submatrix j j).charpoly = Φ.poly s w.val

/-- The action of the twist, corrected by the central cocycle, on the
unramified polynomials of a block sum. -/
def TwistFormula : Prop :=
  ∀ V (a : X.U.CAAt X.D V) s, Φ.Fits a s →
    ∀ᶠ v in cofinite, ∀ hv : v ∉ V, ∀ x : FrobeniusLift (X.U.L v).toMatrixLGroup,
      Quotient.mk _ x = a.val.value v hv →
      ∃ y : FrobeniusLift (X.U.L v).toMatrixLGroup,
        (X.U.L v).twist * x.val * (X.U.L v).twist⁻¹ = (X.U.omega v).val * y.val ∧
        AtPlace Φ (fun h => hv (a.val.good h)) (Quotient.mk _ y) (dual A s)

/-- The local isobaric description is required everywhere outside the
specified level, including places invisible in the global quotient. -/
def OnLevels (O : AutomorphicModel X.D) : Prop :=
  ∀ V (a : X.U.CAAt X.D V), a.val ∈ X.U.CAutAt O V →
    ∃ s, GlobalGL.degree s = n ∧ ∀ v (hv : v ∉ V),
      AtPlace Φ (fun h => hv (a.val.good h)) (a.val.value v hv) s

/-- Automorphic occurrence of the prescribed block polynomials before
testing the triplet condition. -/
def Occurrence (O : AutomorphicModel X.D) : Prop :=
  ∀ ψ : LinearParameters A n, ∃ V, ∃ a : X.U.CAAt X.D V,
    a.val.Automorphic O ∧ Φ.Fits a ψ.val.val

variable {Φ} {O : AutomorphicModel X.D}

theorem TwistFormula.duality (ht : TwistFormula Φ) : Φ.Duality := by
  intro V a s ha hs
  refine ⟨(degree_dual A s).trans hs.1, ?_⟩
  filter_upwards [ha, ht V a s hs] with v he h hv
  obtain ⟨x, hx, g, hg⟩ := he hv
  obtain ⟨y, hy, hp⟩ := h hv x hx
  have hc : g.val * (X.U.omega v).val = (X.U.omega v).val * g.val :=
    Subgroup.mem_centralizer_iff.mp (X.U.omega v).property.2 _ g.property
  rw [hy, ← mul_assoc, hc, mul_assoc, mul_assoc] at hg
  have eq : Quotient.mk (frobeniusConjugacy _) y = a.val.value v hv :=
    (Quotient.sound (show ∃ g : (X.U.L v).dual, g.val * y.val = x.val * g.val from
      ⟨g, mul_left_cancel hg⟩)).trans hx
  rw [eq] at hp
  exact hp

theorem TwistFormula.twisted (ht : TwistFormula Φ) (hp : Φ.Separates)
    {V : Finset (FinitePlace F)} {a : X.U.CAAt X.D V} {ψ : LinearParameters A n}
    (hs : Φ.Fits a ψ.val.val) : a.val.Twisted := by
  filter_upwards [hp, hs.2, ht V a _ hs] with v he h ht' hv
  obtain ⟨x, hx⟩ := Quotient.exists_rep (a.val.value v hv)
  obtain ⟨y, hy, hq⟩ := ht' hv x hx
  have hd : dual A ψ.val.val = ψ.val.val := ψ.property
  rw [hd] at hq
  have eq := he (fun h => hv (a.val.good h)) y x fun w =>
    ((hq w).2 y rfl).trans ((h hv w).2 x hx).symm
  obtain ⟨g, hg⟩ := Quotient.exact eq
  have hc : g.val * (X.U.omega v).val = (X.U.omega v).val * g.val :=
    Subgroup.mem_centralizer_iff.mp (X.U.omega v).property.2 _ g.property
  exact ⟨x, hx, g, by rw [hy, ← mul_assoc, hc, mul_assoc, hg, mul_assoc]⟩

theorem OnLevels.equal (hu : OnLevels Φ O) (hr : Φ.Rigid)
    (hm : ∀ v (hv : v ∉ X.U.bad), Nonempty (Cycles Φ hv))
    {V : Finset (FinitePlace F)} {a b : X.U.CAAt X.D V}
    (ha : a.val ∈ X.U.CAutAt O V) (hb : b.val ∈ X.U.CAutAt O V)
    (he : classOf a = classOf b) : a = b := by
  obtain ⟨s, ds, hs⟩ := hu V a ha
  obtain ⟨r, dr, hr'⟩ := hu V b hb
  have fa : Φ.Fits a s := ⟨ds, Eventually.of_forall hs⟩
  have fb : Φ.Fits b r := ⟨dr, Eventually.of_forall hr'⟩
  obtain rfl := hr V b s r (fa.congr he) fb
  have eq : a.val.value = b.val.value := by
    funext v hv
    obtain ⟨x, hx⟩ := Quotient.exists_rep (a.val.value v hv)
    obtain ⟨y, hy⟩ := Quotient.exists_rep (b.val.value v hv)
    have hh := (hm v (fun h => hv (a.val.good h))).some.separates x y fun w =>
      ((hs v hv w).2 x hx).trans ((hr' v hv w).2 y hy).symm
    exact hx.symm.trans (hh.trans hy)
  suffices ∀ c d : X.U.Family V, c.value = d.value → c = d from Subtype.ext (this _ _ eq)
  rintro ⟨_, c⟩ ⟨_, d⟩ (h : c = d)
  cases h
  rfl

theorem classifies (hu : OnLevels Φ O) (hr : Φ.Rigid) (ht : TwistFormula Φ)
    (hm : ∀ v (hv : v ∉ X.U.bad), Nonempty (Cycles Φ hv)) (ho : Occurrence Φ O) :
    Φ.Classifies O := by
  have hp := separates (Eventually.of_forall hm)
  refine ⟨hr.injective, fun c => ⟨?_, ?_⟩, fun _ _ _ => hu.equal hr hm⟩
  · rintro ⟨V, a, ha, he⟩
    let b : X.U.CAAt X.D V := ⟨a, ha.1⟩
    obtain ⟨s, ds, hs⟩ := hu V b ha
    have hf : Φ.Fits b s := ⟨ds, Eventually.of_forall hs⟩
    obtain ⟨ψ, hψ, _⟩ := hf.image hr ht.duality hp ha.2.2
    exact ⟨ψ, hψ.trans (Subtype.ext he)⟩
  · rintro ⟨ψ, rfl⟩
    obtain ⟨V, a, ha, hs⟩ := ho ψ
    have hw := ht.twisted hp hs
    obtain ⟨φ, hφ, _⟩ := hs.image hr ht.duality hp hw
    have he := hr V a _ _ ((Φ.fits_family φ).congr hφ) hs
    have h : φ = ψ := Subtype.ext (Subtype.ext he)
    exact ⟨V, a.val, ⟨a.property, ha, hw⟩, congrArg Subtype.val (h ▸ hφ.symm : classOf a = Φ.c ψ)⟩

end HeckeFrobeniusBlocks

universe u
open HeckeFrobeniusBlocks HeckeSpectralImage

/-- The local block action supplies separation and the twist test. Full
fixed-level classification also uses rigidity and the two GL inputs. -/
def HeckeFrobeniusBlocksStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
    {A : CuspidalData.{u}} {n : ℕ} {X : HeckeStage F} (Φ : HeckeParameter X E A n),
    ((∀ᶠ v in cofinite, ∀ hv : v ∉ X.U.bad, Nonempty (Cycles Φ hv)) → Φ.Separates) ∧
    (TwistFormula Φ → Φ.Duality) ∧
    (∀ O : AutomorphicModel X.D, (∀ v (hv : v ∉ X.U.bad), Nonempty (Cycles Φ hv)) →
      Φ.Rigid → OnLevels Φ O → LevelUnique Φ O ∧
        (TwistFormula Φ → Occurrence Φ O → Φ.Classifies O))

end Langlands.Stabilization.Global
