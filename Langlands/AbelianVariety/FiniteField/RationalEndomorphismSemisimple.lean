import Langlands.AbelianScheme.Rational
import Langlands.AbelianScheme.SurjectiveHomQuasiSectionProof
import Langlands.AbelianScheme.FiniteEtaleQuotientPropertyDescent
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.FieldHomImage
import Langlands.CategoryTheory.RationalizationDenominators
import Mathlib.RingTheory.Artinian.Ring

/-! # Rational endomorphisms of abelian varieties -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k]
variable {A B : AbelianScheme (Spec (.of k))}

/-- A factorization by a surjective homomorphism and a closed subgroup inclusion. -/
structure SurjectiveClosedFactorization (f : A ⟶ B) where
  /-- The intermediate abelian variety. -/
  image : AbelianScheme (Spec (.of k))
  /-- The homomorphism to the intermediate variety. -/
  projection : A ⟶ image
  /-- The closed subgroup homomorphism. -/
  inclusion : image ⟶ B
  surjective : Surjective (hom projection)
  isClosedImmersion : IsClosedImmersion (hom inclusion)
  fac : projection ≫ inclusion = f

set_option backward.isDefEq.respectTransparency false in
/-- The schematic image of a homomorphism of abelian varieties over a field is
an abelian variety. The schematic image projection is surjective. -/
def schematicImageFactorization (f : A ⟶ B) : SurjectiveClosedFactorization f := by
  have : IsProper ((groupHom f).hom.hom.left ≫ B.X.hom) := by
    rw [Over.w]
    infer_instance
  have : IsProper (groupHom f).hom.hom.left := IsProper.of_comp _ B.X.hom
  let G := GroupScheme.SchematicImageOver.fieldGroup (groupHom f)
  let p := GroupScheme.SchematicImageOver.fieldGroupProjection (groupHom f)
  let j := GroupScheme.SchematicImageOver.fieldGroupInclusion (groupHom f)
  have : IsProper G.X.hom := by
    rw [← Over.w j.hom.hom]
    have : IsClosedImmersion j.hom.hom.left :=
      inferInstanceAs (IsClosedImmersion
        (GroupScheme.SchematicImageOver.fieldGroupInclusion (groupHom f)).hom.hom.left)
    infer_instance
  have : IsProper (p.hom.hom.left ≫ G.X.hom) := by
    rw [Over.w]
    infer_instance
  have : IsProper p.hom.hom.left := IsProper.of_comp _ G.X.hom
  have : IsSchemeTheoreticallyDominant p.hom.hom.left :=
    inferInstanceAs (IsSchemeTheoreticallyDominant
      (GroupScheme.SchematicImageOver.fieldGroupProjection (groupHom f)).hom.hom.left)
  have hp : Surjective p.hom.hom.left :=
    Surjective.of_universallyClosed_of_isDominant _
  have : GeometricallyConnected (p.hom.hom.left ≫ G.X.hom) := by
    rw [Over.w]
    infer_instance
  have hj : IsClosedImmersion j.hom.hom.left :=
    inferInstanceAs (IsClosedImmersion
      (GroupScheme.SchematicImageOver.fieldGroupInclusion (groupHom f)).hom.hom.left)
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  let I : AbelianScheme (Spec (.of k)) :=
    { toCommGroupScheme := { toGrp := G, comm := GroupScheme.isCommMonObj_of_mono j }
      smooth := GroupScheme.SchematicImageOver.smooth_fieldGroup (groupHom f)
      proper := inferInstance
      geometricallyConnected :=
        FiniteEtaleQuotientPropertyDescent.geometricallyConnected_of_comp_of_surjective
          p.hom.hom.left G.X.hom }
  exact ⟨I, Additive.ofMul p, Additive.ofMul j, hp, hj,
    congrArg Additive.ofMul
      (GroupScheme.SchematicImageOver.fieldGroupProjection_inclusion (groupHom f))⟩

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AbelianScheme.Rosati Langlands.AbelianScheme.MumfordPicardClass
open Langlands.AbelianScheme.SurjectiveHomQuasiSection

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Restricting the Mumford map of an ample bundle to an abelian subvariety
and composing with the dual of the inclusion gives a map with finite kernel. -/
private theorem isFinite_kernel_closed_mumford (P : Prerequisites.{u})
    (WA : DualData A) (WB : DualData B) (dA : MumfordData P A)
    (j : B ⟶ A) [IsClosedImmersion (hom j)] :
    IsFinite (GroupScheme.kernel (groupHom (j ≫ dA.hom WA ≫ dualMap P WB WA j))).X.hom := by
  let F := j ≫ dA.hom WA ≫ dualMap P WB WA j
  let Z := GroupScheme.kernel (groupHom F)
  let z : Z.X ⟶ B.X := (GroupScheme.kernelι (groupHom F)).hom.hom
  let c : Z.X ⟶ A.X := z ≫ (groupHom j).hom.hom
  have h1 : ((c ≫ dA.map WA) ≫
      dualSchemeMap homPicardZeroPullback j WB.hasDual WA.hasDual : Z.X ⟶ (WB.dual P).X) = 1 := by
    change ((z ≫ (groupHom j).hom.hom) ≫ dA.map WA) ≫
      (groupHom (dualMap P WB WA j)).hom.hom = 1
    rw [Category.assoc, Category.assoc]
    exact kernelι_comp F
  have h2 := congrArg (Group.pullback (negSection B z)) (congrArg (pointClass P B WB) h1)
  rw [pointClass_one, map_zero, pointClass_dualSchemeMap_hom, group_pullback_pullback,
    negSection_homFamilySpaceMap] at h2
  have hrange := finite_range_of_pullback_negSection_eq_zero P WA dA c h2
  have hc : Function.Injective c.left := by
    have hj : IsClosedImmersion (groupHom j).hom.hom.left :=
      inferInstanceAs (IsClosedImmersion (hom j))
    exact (groupHom j).hom.hom.left.isClosedEmbedding.injective.comp
      z.left.isClosedEmbedding.injective
  exact isFinite_of_injective_of_finite_range Z.X.hom c.left hc hrange

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- An abelian subvariety admits a retraction up to positive multiplication. -/
theorem exists_quasiRetraction_of_isClosedImmersion
    (j : B ⟶ A) [IsClosedImmersion (hom j)] :
    ∃ (r : A ⟶ B) (n : ℕ), 0 < n ∧ j ≫ r = n • 𝟙 B := by
  let P := prerequisites.{u}
  obtain ⟨dA⟩ := nonempty_mumfordData P A
  obtain ⟨dB⟩ := nonempty_mumfordData P B
  let WA := dualData A
  let WB := dualData B
  let v := dA.hom WA ≫ dualMap P WB WA j
  have : IsFinite (GroupScheme.kernel (groupHom (j ≫ v))).X.hom :=
    isFinite_kernel_closed_mumford P WA WB dA j
  have : IsFinite (hom (j ≫ v)) :=
    GroupScheme.HomIsogeny.isFinite_of_finite_kernel (groupHom (j ≫ v))
  obtain ⟨ψ, m, hm, hψ, -⟩ := exists_quasiInverse_of_isIsogeny (dB.hom WB)
    (dB.isIsogeny P WB)
  have hmiso := GroupScheme.fieldMultiplicationIsogeny k (WB.dual P).toGrp
    inferInstance inferInstance inferInstance m hm
  have : IsFinite (hom ψ ≫ hom (dB.hom WB)) := by
    rw [← hom_comp, hψ]
    simpa only [← hom_multiplication, multiplication, natCast_zsmul] using hmiso.1
  have : IsFinite (hom (dB.hom WB)) := (dB.isIsogeny P WB).1
  have : IsFinite (hom ψ) := IsFinite.of_comp _ (hom (dB.hom WB))
  let g := (j ≫ v) ≫ ψ
  have hg : IsFinite (groupHom g).hom.hom.left := by
    change IsFinite (hom (j ≫ v) ≫ hom ψ)
    infer_instance
  have hk : IsFinite (GroupScheme.kernel (groupHom g)).X.hom :=
    MorphismProperty.of_isPullback (GroupScheme.kernel_isPullback_scheme (groupHom g)) hg
  obtain ⟨w, n, hn, -, hw⟩ := exists_quasiInverse_of_isIsogeny g
    (GroupScheme.fieldFiniteKernelIsogeny k B.toGrp (groupHom g)
      inferInstance inferInstance inferInstance hk)
  exact ⟨v ≫ ψ ≫ w, n, hn, by simpa only [g, Category.assoc] using hw⟩

/-- A homomorphism has a generalized inverse up to positive multiplication. -/
theorem exists_comp_comp_eq_nsmul (f : A ⟶ B) :
    ∃ (g : B ⟶ A) (d : ℕ), 0 < d ∧ f ≫ g ≫ f = d • f := by
  obtain ⟨I, p, j, hp, hj, hf⟩ := schematicImageFactorization f
  obtain ⟨s, m, hm, hs⟩ := surjectiveHomQuasiSection k A I p hp
  obtain ⟨r, n, hn, hr⟩ := exists_quasiRetraction_of_isClosedImmersion j
  refine ⟨r ≫ s, m * n, Nat.mul_pos hm hn, ?_⟩
  calc
    f ≫ (r ≫ s) ≫ f = p ≫ (j ≫ r) ≫ (s ≫ p) ≫ j := by
      simp only [← hf, Category.assoc]
    _ = (m * n) • f := by
      rw [hr, hs]
      simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp,
        ← mul_smul, hf]

private theorem endToEnd0_exists_mul_mul_eq (f : End A) :
    ∃ y : End0 A, endToEnd0 A f * y * endToEnd0 A f = endToEnd0 A f := by
  obtain ⟨g, d, hd, hg⟩ := exists_comp_comp_eq_nsmul f.asHom
  let e := CategoryTheory.End.of g
  have he : f * e * f = d • f := CategoryTheory.End.ext hg
  have h := congrArg (endToEnd0 A) he
  rw [map_mul, map_mul, map_nsmul] at h
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨(d : ℚ)⁻¹ • endToEnd0 A e, ?_⟩
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, h, ← Nat.cast_smul_eq_nsmul ℚ,
    inv_smul_smul₀ hdQ]

/-- Every rational endomorphism has a generalized inverse. -/
theorem end0_exists_mul_mul_eq (x : End0 A) : ∃ y : End0 A, x * y * x = x := by
  obtain ⟨a, ha, f, hf⟩ := Langlands.Rationalization.exists_integral_multiple x.asHom
  let e := CategoryTheory.End.of f
  have he : endToEnd0 A e = (a : ℚ) • x := by
    rw [Int.cast_smul_eq_zsmul]
    exact congrArg CategoryTheory.End.of hf
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hx : x = (a : ℚ)⁻¹ • endToEnd0 A e := by
    rw [he, inv_smul_smul₀ haQ]
  obtain ⟨y, hy⟩ := endToEnd0_exists_mul_mul_eq e
  refine ⟨(a : ℚ) • y, ?_⟩
  calc
    x * ((a : ℚ) • y) * x = x * y * endToEnd0 A e := by
      rw [he, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    _ = (a : ℚ)⁻¹ • endToEnd0 A e := by
      rw [hx, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, hy]
    _ = x := hx.symm

/-- The finite-dimensional rational endomorphism algebra of an abelian
variety is semisimple. -/
theorem isSemisimpleRing_end0 (A : AbelianScheme (Spec (.of k)))
    [Module.Finite ℚ (End0 A)] : IsSemisimpleRing (End0 A) := by
  have : IsArtinianRing (End0 A) := isArtinian_of_tower ℚ inferInstance
  apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨y, hy⟩ := end0_exists_mul_mul_eq x
  have hIdem : IsIdempotentElem (y * x) := by
    change (y * x) * (y * x) = y * x
    rw [← mul_assoc (y * x) y x, mul_assoc y x y, mul_assoc y (x * y) x, hy]
  have hNil : IsNilpotent (y * x) := by
    obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := End0 A)
    have hmem := Ideal.pow_mem_pow ((Ring.jacobson (End0 A)).mul_mem_left y hx) N
    rw [← Ideal.jacobson_bot, hN] at hmem
    exact ⟨N, Ideal.mem_bot.mp hmem⟩
  have hzero := hIdem.eq_zero_of_isNilpotent hNil
  exact Ideal.mem_bot.mpr (by rw [← hy, mul_assoc, hzero, mul_zero])

end Langlands.AbelianScheme
