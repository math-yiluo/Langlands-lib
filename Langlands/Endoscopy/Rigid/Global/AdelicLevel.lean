import Langlands.Endoscopy.Rigid.Global.AdelicComplex
import Langlands.Endoscopy.Rigid.Global.FiniteClasses

/-! # The adelic complex at a finite index

This is the degree-two quotient of `C^•(𝔸,Tᵢ → Uᵢ)` in Kaletha,
*Global rigid inner forms*, §3.5. The projection from `AdelicComplex.H2`
forgets the compatibility of the family of comparison cochains, not the
second torus component at the chosen index.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois Resolution

universe u

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "Ā" => GeometricAdeles F
local notation "K" => AlgebraicClosure F

namespace AdelicLevel

/-- A degree-two cocycle of the adelic two-term resolution at `i`. -/
structure Cocycle where
  a : Γ × Γ → AdelicT ι i
  b : Γ → AdelicU ι i
  continuous_a : Continuous a
  continuous_b : Continuous b
  closed : groupCohomology.IsMulCocycle₂ a
  compatible : ∀ σ τ, isogeny ι i Ā (a (σ, τ)) * b (σ * τ) = b σ * (σ • b τ)

variable {ι i}

theorem Cocycle.ext {c d : Cocycle ι i} (ha : c.a = d.a) (hb : c.b = d.b) : c = d := by
  cases c
  cases d
  cases ha
  cases hb
  rfl

/-- A degree-one cochain with differential the ratio of two degree-two cocycles. -/
structure Change (c d : Cocycle ι i) where
  t : Γ → AdelicT ι i
  u : AdelicU ι i
  continuous_t : Continuous t
  first : ∀ σ τ, c.a (σ, τ) * t (σ * τ) = t σ * (σ • t τ) * d.a (σ, τ)
  second : ∀ σ, c.b σ * (σ • u) = isogeny ι i Ā (t σ) * u * d.b σ

namespace Change

variable {c d e : Cocycle ι i}

/-- The trivial comparison. -/
def refl (c : Cocycle ι i) : Change c c where
  t _ := 1
  u := 1
  continuous_t := continuous_const
  first _ _ := by rw [smul_one, one_mul, one_mul, mul_one]
  second _ := by rw [map_one, smul_one, one_mul, one_mul, mul_one]

private theorem reverse_eq {G : Type*} [CommGroup G] {x y a b r : G}
    (h : x * r = a * b * y) : y * r⁻¹ = a⁻¹ * b⁻¹ * x := by
  apply mul_right_cancel (b := r)
  rw [inv_mul_cancel_right, ← mul_inv, mul_assoc, h, inv_mul_cancel_left]

private theorem compose_eq {G : Type*} [CommGroup G] {x y z a b r a' b' r' : G}
    (h : x * r = a * b * y) (k : y * r' = a' * b' * z) :
    x * (r * r') = a * a' * (b * b') * z := by
  rw [← mul_assoc, h, mul_assoc (a * b), k]
  ac_rfl

/-- Reverse the comparison by taking inverses. -/
def symm (w : Change c d) : Change d c where
  t σ := (w.t σ)⁻¹
  u := w.u⁻¹
  continuous_t := w.continuous_t.inv
  first σ τ := by rw [smul_inv']; exact reverse_eq (w.first σ τ)
  second σ := by rw [map_inv, smul_inv']; exact reverse_eq (w.second σ)

/-- Compose comparisons by multiplying the cochains. -/
def trans (w : Change c d) (w' : Change d e) : Change c e where
  t σ := w.t σ * w'.t σ
  u := w.u * w'.u
  continuous_t := w.continuous_t.mul w'.continuous_t
  first σ τ := by rw [smul_mul']; exact compose_eq (w.first σ τ) (w'.first σ τ)
  second σ := by rw [map_mul, smul_mul']; exact compose_eq (w.second σ) (w'.second σ)

end Change

variable (ι i)

/-- Quotient relation for total coboundaries at the given index. -/
def cohomologous : Setoid (Cocycle ι i) where
  r c d := Nonempty (Change c d)
  iseqv := ⟨fun c => ⟨Change.refl c⟩, fun h => h.map Change.symm,
    fun h k => h.elim fun w => k.map w.trans⟩

/-- Degree-two hypercohomology at the given index. -/
abbrev H2 := Quotient (cohomologous ι i)

variable {ι i}

/-- Take the class modulo total coboundaries. -/
def Cocycle.toClass (c : Cocycle ι i) : H2 ι i := Quotient.mk _ c

theorem Cocycle.toClass_eq_iff {c d : Cocycle ι i} :
    c.toClass = d.toClass ↔ Nonempty (Change c d) := Quotient.eq

variable {j : Index F}

/-- Apply the resolution transitions to the two coordinates of a cocycle. -/
def Cocycle.down (h : i ≤ j) (c : Cocycle ι j) : Cocycle ι i where
  a g := downT ι Ā h (c.a g)
  b σ := downU ι Ā h (c.b σ)
  continuous_a := continuous_of_discreteTopology.comp c.continuous_a
  continuous_b := continuous_of_discreteTopology.comp c.continuous_b
  closed σ τ υ := by
    simpa only [map_mul, downT_smul] using congrArg (downT ι Ā h) (c.closed σ τ υ)
  compatible σ τ := by
    simpa only [map_mul, downU_smul, downU_isogeny] using
      congrArg (downU ι Ā h) (c.compatible σ τ)

/-- Apply the resolution transitions to the two coordinates of a comparison. -/
def Change.down (h : i ≤ j) {c d : Cocycle ι j} (w : Change c d) :
    Change (c.down h) (d.down h) where
  t σ := downT ι Ā h (w.t σ)
  u := downU ι Ā h w.u
  continuous_t := continuous_of_discreteTopology.comp w.continuous_t
  first σ τ := by
    simpa only [Cocycle.down, map_mul, downT_smul] using congrArg (downT ι Ā h) (w.first σ τ)
  second σ := by
    simpa only [Cocycle.down, map_mul, downU_smul, downU_isogeny] using
      congrArg (downU ι Ā h) (w.second σ)

variable (ι i)

/-- Principal points of the band mapped into the first adelic torus. -/
def component : LevelPoints ι i K →* AdelicT ι i :=
  (embed ι i Ā).comp (LevelPoints.adelize ι i)

variable {ι i}

theorem component_smul (σ : Γ) (p : LevelPoints ι i K) :
    component ι i (σ • p) = σ • component ι i p := by
  rw [component, MonoidHom.comp_apply, LevelPoints.adelize_smul, embed_smul]
  rfl

theorem component_isogeny (p : LevelPoints ι i K) :
    isogeny ι i Ā (component ι i p) = 1 := isogeny_embed _ _ _ _

theorem down_component (h : i ≤ j) (p : LevelPoints ι j K) :
    downT ι Ā h (component ι j p) = component ι i (LevelPoints.transition ι K h p) := by
  change downT ι Ā h (embed ι j Ā (LevelPoints.adelize ι j p)) = _
  rw [downT_embed, LevelPoints.transition_adelize]
  rfl

/-- Embed an adelic band-valued cocycle into the finite complex. -/
def ofBand (c : AdelicBandCocycle ι) (i : Index F) : Cocycle ι i where
  a g := embed ι i Ā (proj ι i Ā (c.val g))
  b _ := 1
  continuous_a := continuous_of_discreteTopology.comp ((proj ι i Ā).continuous.comp c.property)
  continuous_b := continuous_const
  closed σ τ υ := by
    have e := congrArg (fun p : P ι Ā => embed ι i Ā (proj ι i Ā p)) (c.val.cocycle σ τ υ)
    simpa only [map_mul, proj_adelic_smul, embed_smul] using e
  compatible _ _ := by rw [isogeny_embed, smul_one]

/-- Embed a global finite-level cocycle into the finite adelic complex. -/
def ofGlobal (c : LevelCocycle ι i) : Cocycle ι i where
  a g := component ι i (c.val g)
  b _ := 1
  continuous_a := continuous_of_discreteTopology.comp c.property
  continuous_b := continuous_const
  closed σ τ υ := by
    simpa only [map_mul, component_smul] using congrArg (component ι i) (c.val.cocycle σ τ υ)
  compatible _ _ := by rw [component_isogeny, smul_one]

end AdelicLevel

namespace LevelH2

/-- Principal adelic image of a finite band class. -/
def adelicImage (x : LevelH2 ι i) : AdelicLevel.H2 ι i :=
  Quotient.lift (fun c : LevelCocycle ι i => (AdelicLevel.ofGlobal c).toClass) (by
    rintro c d ⟨v, hv, h⟩
    apply AdelicLevel.Cocycle.toClass_eq_iff.mpr
    refine ⟨{ t := fun σ => AdelicLevel.component ι i (v σ)
              u := 1
              continuous_t := continuous_of_discreteTopology.comp hv
              first := fun σ τ => ?_
              second := fun σ => ?_ }⟩
    · simpa only [AdelicLevel.ofGlobal, map_mul, AdelicLevel.component_smul] using
        congrArg (AdelicLevel.component ι i) (h σ τ)
    · simp only [AdelicLevel.ofGlobal, smul_one, AdelicLevel.component_isogeny, one_mul]) x

end LevelH2

namespace AdelicComplex

variable {ι} {S : Tower F}

/-- Read a compatible cocycle at one stage. -/
def Cocycle.atStage (c : Cocycle ι S) (n : ℕ) : AdelicLevel.Cocycle ι (S.stage n) where
  a := c.a n
  b := c.b n
  continuous_a := c.continuous_a n
  continuous_b := c.continuous_b n
  closed := c.closed n
  compatible := c.compatible n

theorem Cocycle.down_atStage (c : Cocycle ι S) {m n : ℕ} (h : m ≤ n) :
    (c.atStage n).down (S.mono h) = c.atStage m := by
  exact AdelicLevel.Cocycle.ext (funext (c.down_a m n h)) (funext (c.down_b m n h))

/-- Read a compatible change of representatives at one stage. -/
def Change.atStage {c d : Cocycle ι S} (w : Change c d) (n : ℕ) :
    AdelicLevel.Change (c.atStage n) (d.atStage n) where
  t := w.t n
  u := w.u n
  continuous_t := w.continuous_t n
  first := w.first n
  second := w.second n

/-- The projection from the inverse-limit cohomology to a finite-level quotient. -/
def H2.atStage (x : H2 ι S) (n : ℕ) : AdelicLevel.H2 ι (S.stage n) :=
  Quotient.lift (fun c : Cocycle ι S => (c.atStage n).toClass)
    (by
      intro c d h
      change Nonempty (Change c d) at h
      exact AdelicLevel.Cocycle.toClass_eq_iff.mpr (h.map fun w => w.atStage n)) x

theorem ofBand_atStage (c : AdelicBandCocycle ι) (n : ℕ) :
    (ofBand S c).atStage n = AdelicLevel.ofBand c (S.stage n) := rfl

theorem ofBand_adelize_atStage (c : BandCocycle ι) (n : ℕ) :
    (ofBand S c.adelize).atStage n = AdelicLevel.ofGlobal (c.finiteImage (S.stage n)) := rfl

end AdelicComplex

variable {ι} {S : Tower F}

/-- The finite projection of the continuous adelic image is the adelic image
of the finite band class. -/
theorem BandH2.adelicImage_atStage (x : BandH2 ι) (n : ℕ) :
    (x.adelicImage S).atStage n = (x.finiteImage (S.stage n)).adelicImage := by
  induction x using Quotient.inductionOn with
  | _ c => rfl

end Langlands.Endoscopy.Rigid.Global
