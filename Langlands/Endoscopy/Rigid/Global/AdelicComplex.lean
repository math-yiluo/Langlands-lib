import Langlands.Endoscopy.Rigid.Global.AdelicResolution
import Langlands.Endoscopy.Rigid.Global.Gerbe

/-! # The adelic comparison in degree two

Kaletha, *Global rigid inner forms*, §3.5, pp. 39–40. The inverse limit is
taken on cochains, including the cochains witnessing equality of classes.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois Resolution

universe u

variable {F : Type u} [Field F] [NumberField F]
  (ι : PlaceEmbeddings F (AlgebraicClosure F)) (S : Tower F)

/-- Continuous two-cocycles of the rigid band over the geometric adeles. -/
abbrev AdelicBandCocycle :=
  {c : NormalizedTwoCocycle Gal(AlgebraicClosure F/F) (P ι (GeometricAdeles F)) // Continuous c}

namespace AdelicComplex

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "Ā" => GeometricAdeles F

/-- A degree-two cocycle of the inverse limit complex for `T → U`. -/
structure Cocycle where
  a : ∀ n, Γ × Γ → AdelicT ι (S.stage n)
  b : ∀ n, Γ → AdelicU ι (S.stage n)
  continuous_a : ∀ n, Continuous (a n)
  continuous_b : ∀ n, Continuous (b n)
  down_a : ∀ m n (h : m ≤ n) g, downT ι Ā (S.mono h) (a n g) = a m g
  down_b : ∀ m n (h : m ≤ n) σ, downU ι Ā (S.mono h) (b n σ) = b m σ
  closed : ∀ n, groupCohomology.IsMulCocycle₂ (a n)
  compatible : ∀ n σ τ, isogeny ι (S.stage n) Ā (a n (σ, τ)) * b n (σ * τ) =
    b n σ * (σ • b n τ)

variable {ι S}

/-- A degree-one cochain whose total differential is the ratio of two cocycles. -/
structure Change (c d : Cocycle ι S) where
  t : ∀ n, Γ → AdelicT ι (S.stage n)
  u : ∀ n, AdelicU ι (S.stage n)
  continuous_t : ∀ n, Continuous (t n)
  down_t : ∀ m n (h : m ≤ n) σ, downT ι Ā (S.mono h) (t n σ) = t m σ
  down_u : ∀ m n (h : m ≤ n), downU ι Ā (S.mono h) (u n) = u m
  first : ∀ n σ τ, c.a n (σ, τ) * t n (σ * τ) = t n σ * (σ • t n τ) * d.a n (σ, τ)
  second : ∀ n σ, c.b n σ * (σ • u n) = isogeny ι (S.stage n) Ā (t n σ) * u n * d.b n σ

namespace Change

variable {c d e : Cocycle ι S}

/-- The trivial cochain. -/
def refl (c : Cocycle ι S) : Change c c where
  t _ _ := 1
  u _ := 1
  continuous_t _ := continuous_const
  down_t _ _ _ _ := map_one _
  down_u _ _ _ := map_one _
  first _ _ _ := by rw [smul_one, one_mul, one_mul, mul_one]
  second _ _ := by rw [map_one, smul_one, one_mul, one_mul, mul_one]

private theorem reverse_eq {G : Type*} [CommGroup G] {x y a b r : G}
    (h : x * r = a * b * y) : y * r⁻¹ = a⁻¹ * b⁻¹ * x := by
  apply mul_right_cancel (b := r)
  rw [inv_mul_cancel_right, ← mul_inv, mul_assoc, h, inv_mul_cancel_left]

private theorem compose_eq {G : Type*} [CommGroup G] {x y z a b r a' b' r' : G}
    (h : x * r = a * b * y) (k : y * r' = a' * b' * z) :
    x * (r * r') = a * a' * (b * b') * z := by
  rw [← mul_assoc, h, mul_assoc (a * b), k]
  ac_rfl

/-- Pointwise inversion reverses the comparison. -/
def symm (w : Change c d) : Change d c where
  t n σ := (w.t n σ)⁻¹
  u n := (w.u n)⁻¹
  continuous_t n := (w.continuous_t n).inv
  down_t m n h σ := by rw [map_inv, w.down_t m n h]
  down_u m n h := by rw [map_inv, w.down_u m n h]
  first n σ τ := by rw [smul_inv']; exact reverse_eq (w.first n σ τ)
  second n σ := by rw [map_inv, smul_inv']; exact reverse_eq (w.second n σ)

/-- Pointwise multiplication composes comparisons. -/
def trans (w : Change c d) (w' : Change d e) : Change c e where
  t n σ := w.t n σ * w'.t n σ
  u n := w.u n * w'.u n
  continuous_t n := (w.continuous_t n).mul (w'.continuous_t n)
  down_t m n h σ := by rw [map_mul, w.down_t m n h, w'.down_t m n h]
  down_u m n h := by rw [map_mul, w.down_u m n h, w'.down_u m n h]
  first n σ τ := by rw [smul_mul']; exact compose_eq (w.first n σ τ) (w'.first n σ τ)
  second n σ := by rw [map_mul, smul_mul']; exact compose_eq (w.second n σ) (w'.second n σ)

end Change

variable (ι S)

/-- Equality modulo total coboundaries. -/
def cohomologous : Setoid (Cocycle ι S) where
  r c d := Nonempty (Change c d)
  iseqv := ⟨fun c => ⟨Change.refl c⟩, fun h => h.map Change.symm,
    fun h k => h.elim fun w => k.map w.trans⟩

/-- The degree-two adelic hypercohomology of the inverse limit complex. -/
abbrev H2 := Quotient (cohomologous ι S)

variable {ι S}

/-- Pass from a total cocycle to its cohomology class. -/
def Cocycle.toClass (c : Cocycle ι S) : H2 ι S := Quotient.mk _ c

theorem Cocycle.toClass_eq_iff {c d : Cocycle ι S} :
    c.toClass = d.toClass ↔ Nonempty (Change c d) := Quotient.eq

variable (S)

/-- The finite-level coefficient map to the first term of the complex. -/
def component (ι : PlaceEmbeddings F (AlgebraicClosure F)) (n : ℕ) :
    P ι Ā →* AdelicT ι (S.stage n) :=
  (embed ι (S.stage n) Ā).comp (proj ι (S.stage n) Ā).toMonoidHom

theorem continuous_component (n : ℕ) : Continuous (component S ι n) :=
  (continuous_of_discreteTopology (f := embed ι (S.stage n) Ā)).comp (proj ι (S.stage n) Ā).continuous

theorem component_smul (n : ℕ) (σ : Γ) (p : P ι Ā) :
    component S ι n (σ • p) = σ • component S ι n p :=
  embed_smul σ (proj ι (S.stage n) _ p)

theorem down_component {m n : ℕ} (h : m ≤ n) (p : P ι Ā) :
    downT ι Ā (S.mono h) (component S ι n p) = component S ι m p := by
  change downT _ _ _ (embed _ _ _ (proj _ _ _ p)) = embed _ _ _ (proj _ _ _ p)
  rw [downT_embed, proj_transition]

theorem isogeny_component (n : ℕ) (p : P ι Ā) :
    isogeny ι (S.stage n) Ā (component S ι n p) = 1 :=
  isogeny_embed _ _ _ _

/-- An adelic band cocycle gives the pair formed by its image and the trivial cochain. -/
def ofBand (c : AdelicBandCocycle ι) : Cocycle ι S where
  a n g := component S ι n (c.val g)
  b _ _ := 1
  continuous_a n := (continuous_component S n).comp c.property
  continuous_b _ := continuous_const
  down_a _ _ h _ := down_component S h _
  down_b _ _ _ _ := map_one _
  closed n σ τ υ := by
    have e := congrArg (component S ι n) (c.val.cocycle σ τ υ)
    rw [map_mul, map_mul, component_smul] at e
    exact e
  compatible n σ τ := by rw [isogeny_component, smul_one]

theorem ofBand_congr {c d : AdelicBandCocycle ι} (v : Γ → P ι Ā) (hv : Continuous v)
    (h : ∀ σ τ, c.val (σ, τ) * v (σ * τ) = v σ * (σ • v τ) * d.val (σ, τ)) :
    (ofBand S c).toClass = (ofBand S d).toClass := by
  apply Cocycle.toClass_eq_iff.mpr
  refine ⟨{
    t := fun n σ => component S ι n (v σ)
    u := fun _ => 1
    continuous_t := fun n => (continuous_component S n).comp hv
    down_t := fun _ _ h' _ => down_component S h' _
    down_u := fun _ _ _ => map_one _
    first := fun n σ τ => ?_
    second := fun n σ => ?_ }⟩
  · have e := congrArg (component S ι n) (h σ τ)
    simp only [map_mul, component_smul] at e
    exact e
  · change 1 * (σ • (1 : AdelicU ι (S.stage n))) = isogeny _ _ _ (component S ι n _) * 1 * 1
    simp only [isogeny_component, smul_one, one_mul]

end AdelicComplex

variable {ι}

/-- Change a continuous global band cocycle to geometric adelic coefficients. -/
def BandCocycle.adelize (c : BandCocycle ι) : AdelicBandCocycle ι :=
  ⟨{ toFun := fun g => adelizeBand ι (c.val g)
     cocycle := fun σ τ υ => by
       have e := congrArg (adelizeBand ι) (c.val.cocycle σ τ υ)
       rw [map_mul, map_mul, adelizeBand_smul] at e
       exact e
     normalized := by rw [c.val.normalized, map_one] },
    (adelizeBand ι).continuous.comp c.property⟩

/-- The image of a global band class in the adelic hypercohomology in Proposition 3.5.2. -/
def BandH2.adelicImage (ξ : BandH2 ι) : AdelicComplex.H2 ι S :=
  Quotient.lift (fun c : BandCocycle ι => (AdelicComplex.ofBand S c.adelize).toClass) (by
    rintro c d ⟨v, hv, h⟩
    apply AdelicComplex.ofBand_congr S (fun σ => adelizeBand ι (v σ))
      ((adelizeBand ι).continuous.comp hv)
    intro σ τ
    have e := congrArg (adelizeBand ι) (h σ τ)
    simp only [map_mul, adelizeBand_smul] at e
    exact e) ξ

theorem BandCocycle.adelicImage_toClass (c : BandCocycle ι) :
    c.toClass.adelicImage S = (AdelicComplex.ofBand S c.adelize).toClass := rfl

end Langlands.Endoscopy.Rigid.Global
