import Langlands.Endoscopy.Rigid.Global.AdelicComplex
import Langlands.Endoscopy.Rigid.Global.InducedBand
import Langlands.Endoscopy.Rigid.Global.ShapiroCochain
import Langlands.Endoscopy.Rigid.Global.DecompositionSection

/-! # The adelic class obtained from local rigid two-cocycles

Kaletha, *Global rigid inner forms*, §3.5 and Appendix B. The product is
formed on continuous cocycles before passing to adelic hypercohomology.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois ClassFieldTheory.Local InducedBand

universe u

section LocalAction

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- Each local level has continuous action, since an open subgroup fixes
both the arguments and the values of a representative. -/
instance (i : Level K L) : ContinuousSMul Gal(L/K) (LevelU i) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  let H (a : i.Quot) := unitOpenStabilizer K L (f.val a)
  let D := i.subgroup.toSubgroup ⊓ ⨅ a, (H a).toSubgroup
  have ho : IsOpen (D : Set Gal(L/K)) := by
    unfold D
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact i.subgroup.toOpenSubgroup.isOpen.inter (isOpen_iInter_of_finite fun a => (H a).isOpen)
  refine Subgroup.isOpen_mono (H₁ := D) ?_ ho
  intro σ hσ
  change levelUAction i σ (QuotientGroup.mk f) = QuotientGroup.mk f
  rw [levelUAction_mk]
  apply congrArg QuotientGroup.mk
  refine Subtype.ext (funext fun a => ?_)
  have h : σ⁻¹ • a = a := by
    obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective a
    change ((σ⁻¹ : Gal(L/K)) : i.Quot) * (τ : i.Quot) = _
    rw [(QuotientGroup.eq_one_iff _).mpr (i.subgroup.inv_mem hσ.1), one_mul]
  change (σ • f.val) a = f.val a
  rw [LevelMaps.smul_apply, h]
  exact Units.ext (show σ (f.val a : L) = (f.val a : L) from Subgroup.mem_iInf.mp hσ.2 a)

instance : ContinuousSMul Gal(L/K) (U K L) :=
  ⟨(continuous_pi fun i => continuous_fst.smul
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

end LocalAction

namespace AdelicShapiro

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "D(" v ")" => Gal(AlgebraicClosure (Completion v)/Completion v)
local notation "Uᵥ(" v ")" => U (Completion v) (AlgebraicClosure (Completion v))

/-- A system of normalized continuous local factor sets. -/
abbrev Cocycles (F : Type u) [Field F] [NumberField F] :=
  ∀ v : Place F, {c : NormalizedTwoCocycle D(v) Uᵥ(v) // Continuous c}

/-- One normalized continuous retraction for each decomposition group. -/
abbrev Sections := ∀ v : Place F, ShapiroSection (decomp ι v)

variable {ι} (s r : Sections ι) (c : Cocycles F)

/-- Shapiro's formula at all places for the given pair of global automorphisms. -/
def family (g : Γ × Γ) : InducedBand ι where
  val v := (s v).two (c v).val g.1 g.2
  continuous v := (s v).continuous_two _ (c v).property continuous_const continuous_const continuous_id
  equivariant v d t := (s v).two_equivariant _ _ _ t d

variable (ι) in
/-- Localize a character of the global band and evaluate it on a local band element. -/
def localValue (i : Index F) (v : Place F) (φ : M ι i) : Uᵥ(v) →* (AlgebraicClosure (Completion v))ˣ where
  toFun a := (proj ι i _ (bandLocalization ι v a)).eval φ
  map_one' := by rw [map_one, map_one, LevelPoints.one_eval]
  map_mul' a b := by rw [map_mul, map_mul, LevelPoints.mul_eval]

theorem coordinate_family (i : Index F) (v : Place F) (t : Γ) (φ : M ι i) (g : Γ × Γ) :
    coordinate ι i v t φ (family s c g).assemble =
      localValue ι i v φ ((s v).two (c v).val g.1 g.2 t) := coordinate_assemble _ _ _ _ _

/-- The product of the local Shapiro cocycles with adelic band coefficients. -/
def cocycle : AdelicBandCocycle ι :=
  ⟨{ toFun := fun g => (family s c g).assemble
     cocycle := fun σ τ υ => by
       apply coordinate_ext
       intro i v t φ
       rw [map_mul, map_mul, coordinate_smul]
       simp only [coordinate_family, ← map_mul]
       rw [ShapiroSection.two_cocycle]
     normalized := by
       apply coordinate_ext
       intro i v t φ
       rw [map_one, coordinate_family, ShapiroSection.two_normalized, map_one] },
    continuous_assemble (family s c) fun v => (s v).continuous_two _ (c v).property
      (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst) continuous_snd⟩

theorem coordinate_cocycle (i : Index F) (v : Place F) (t : Γ) (φ : M ι i) (σ τ : Γ) :
    coordinate ι i v t φ ((cocycle s c).val (σ, τ)) =
      localValue ι i v φ ((s v).two (c v).val σ τ t) := coordinate_family s c i v t φ (σ, τ)

/-- Restriction to the decomposition group followed by evaluation at the identity. -/
theorem restrict_cocycle (i : Index F) (v : Place F) (φ : M ι i) (d e : D(v)) :
    coordinate ι i v 1 φ ((cocycle s c).val (decomp ι v d, decomp ι v e)) =
      localValue ι i v φ ((c v).val (d, e)) := by
  rw [coordinate_cocycle, ShapiroSection.two_restrict]

/-- An induced one-cochain comparing different choices of retractions. -/
def change (σ : Γ) : InducedBand ι where
  val v := (s v).change (r v) (c v).val σ
  continuous v := (s v).continuous_change _ _ (c v).property continuous_const continuous_id
  equivariant v d t := (s v).change_equivariant _ _ _ t d

theorem coordinate_change (i : Index F) (v : Place F) (t : Γ) (φ : M ι i) (σ : Γ) :
    coordinate ι i v t φ (change s r c σ).assemble =
      localValue ι i v φ ((s v).change (r v) (c v).val σ t) := coordinate_assemble _ _ _ _ _

theorem sections_congr (S : Tower F) :
    (AdelicComplex.ofBand S (cocycle s c)).toClass =
      (AdelicComplex.ofBand S (cocycle r c)).toClass := by
  apply AdelicComplex.ofBand_congr S (fun σ => (change s r c σ).assemble)
  · exact continuous_assemble (change s r c) fun v =>
      (s v).continuous_change _ _ (c v).property continuous_fst continuous_snd
  intro σ τ
  apply coordinate_ext
  intro i v t φ
  simp only [map_mul, coordinate_smul, coordinate_cocycle, coordinate_change]
  simpa only [map_mul] using congrArg (localValue ι i v φ)
    ((s v).change_spec (r v) (c v).val σ τ t)

variable (b : ∀ v : Place F, D(v) → Uᵥ(v)) (hb : ∀ v, Continuous (b v))

/-- The induced local one-cochains for a change of representatives. -/
def one (σ : Γ) : InducedBand ι where
  val v := (s v).oneCochain (b v) σ
  continuous v := (s v).continuous_oneCochain (hb v) continuous_const continuous_id
  equivariant v d t := (s v).oneCochain_equivariant _ _ t d

theorem coordinate_one (i : Index F) (v : Place F) (t : Γ) (φ : M ι i) (σ : Γ) :
    coordinate ι i v t φ (one s b hb σ).assemble =
      localValue ι i v φ ((s v).oneCochain (b v) σ t) := coordinate_assemble _ _ _ _ _

variable (ι) in
/-- The adelic comparison class attached to the family of local cocycles. -/
def adelicClass (S : Tower F) : AdelicComplex.H2 ι S :=
  (AdelicComplex.ofBand S (cocycle (decompositionSection ι) c)).toClass

include hb in
theorem adelicClass_congr (ι : PlaceEmbeddings F (AlgebraicClosure F)) (S : Tower F)
    (c' : Cocycles F) (h : ∀ v d e, (c v).val (d, e) * b v (d * e) =
      b v d * (d • b v e) * (c' v).val (d, e)) :
    adelicClass ι c S = adelicClass ι c' S := by
  let s := decompositionSection ι
  apply AdelicComplex.ofBand_congr S (fun σ => (one s b hb σ).assemble)
  · exact continuous_assemble (one s b hb) fun v =>
      (s v).continuous_oneCochain (hb v) continuous_fst continuous_snd
  intro σ τ
  apply coordinate_ext
  intro i v t φ
  simp only [map_mul, coordinate_smul, coordinate_cocycle, coordinate_one]
  simpa only [map_mul] using congrArg (localValue ι i v φ)
    ((s v).two_congr (c v).val (c' v).val (b v) (h v) σ τ t)

end AdelicShapiro

end Langlands.Endoscopy.Rigid.Global
