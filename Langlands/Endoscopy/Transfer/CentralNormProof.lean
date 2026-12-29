import Langlands.Endoscopy.Transfer.CentralNorm
import Langlands.GroupScheme.Reductive.CenterBaseChangeProof
import Langlands.GroupScheme.Reductive.RelativeCentralQuotientCenter
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.HomScheme.ConjugationMap

/-! # Central norms, strong regularity and relative factors -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.CentralNorm
open Langlands.GroupScheme SimultaneousTransfer GeometricTransfer
open CentralTranslation (regular)
open scoped SimultaneousTransfer.PointInstances

universe u v

section
variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}

private theorem centralBase {x : rationalPoints G} (hx : x ∈ centralPoints G) :
    baseChangeBasePoint (toAlgebraicClosure F) G x ∈
      centralPoints ((GroupScheme.baseChange (toAlgebraicClosure F)).obj G) := by
  rw [centralPoints, center_baseChange, HomScheme.mem_baseChange_basePoints_iff,
    baseChangeBasePoint, MulEquiv.apply_symm_apply]
  exact (center G).comp_mem _ hx

private theorem mulBase (x y : rationalPoints G) :
    baseChangeBasePoint (toAlgebraicClosure F) G (x * y) =
      baseChangeBasePoint (toAlgebraicClosure F) G x *
        baseChangeBasePoint (toAlgebraicClosure F) G y := by
  rw [baseChangeBasePoint, constantPoint_mul, map_mul]
  rfl

private theorem projectCentral (E : Auxiliary θ φ) (w : centralPoints J) :
    E.project w.val ∈ centralPoints H := by
  let : Flat E.π.hom.hom.left := E.quotient.1
  let : Surjective E.π.hom.hom.left := E.quotient.2.1
  exact center_le_comap_of_flat_surjective_hom E.π _ w.property

private theorem regularModel_mul (α : G ≅ G) {z : rationalPoints G} (hz : z ∈ centralPoints G)
    (p : rationalPoints G) : Nonempty (RegularModel α (z * p)) ↔ Nonempty (RegularModel α p) := by
  have h := adjointAt_mul_of_mem_center α hz p
  exact ⟨Nonempty.map (RegularModel.ofAdjointAt h.symm), Nonempty.map (RegularModel.ofAdjointAt h)⟩

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

private theorem related_mul (C : NormChart α θ) {z : rationalPoints G} {w : rationalPoints H}
    (hz : z ∈ centralPoints G) (hw : w ∈ centralPoints H)
    (t : rationalPoints C.P.torus.toGrp) (hs : C.sourceT t = z) (ht : C.targetT (C.ξPoints t) = w)
    {δ p} (h : C.Related δ p) : C.Related (w * δ) (z * p) := by
  obtain ⟨s, x, y, rfl, rfl⟩ := h
  refine ⟨t * s, x, y, ?_, ?_⟩
  · rw [map_mul, hs, mul_assoc, rationalTwist_conj_mul α hz]
  · rw [map_mul, map_mul, ht, mul_assoc, rationalTwist_conj_mul θ hw]

private theorem related_iff (C : NormChart α θ) {z : rationalPoints G} {w : rationalPoints H}
    (hz : z ∈ centralPoints G) (hw : w ∈ centralPoints H)
    (t : rationalPoints C.P.torus.toGrp) (hs : C.sourceT t = z) (ht : C.targetT (C.ξPoints t) = w)
    (δ p) : C.Related (w * δ) (z * p) ↔ C.Related δ p := by
  refine ⟨fun h => ?_, related_mul C hz hw t hs ht⟩
  have h' := related_mul C ((centralPoints G).inv_mem hz) ((centralPoints H).inv_mem hw)
    t⁻¹ (by rw [map_inv, hs]) (by rw [map_inv, map_inv, ht]) h
  rwa [inv_mul_cancel_left, inv_mul_cancel_left] at h'

private theorem strong_iff (C : NormChart α θ) {z : rationalPoints G} {w : rationalPoints H}
    (hz : z ∈ centralPoints G) (hw : w ∈ centralPoints H)
    (t : rationalPoints C.P.torus.toGrp) (hs : C.sourceT t = z) (ht : C.targetT (C.ξPoints t) = w)
    (δ) : C.Strong (w * δ) ↔ C.Strong δ := by
  have r := related_iff C hz hw t hs ht δ
  constructor
  · rintro ⟨p, h, m⟩
    refine ⟨z⁻¹ * p, (r _).mp ?_, (regularModel_mul α ((centralPoints G).inv_mem hz) p).mpr m⟩
    rwa [mul_inv_cancel_left]
  · rintro ⟨p, h, m⟩
    exact ⟨z * p, (r _).mpr h, (regularModel_mul α hz p).mpr m⟩

variable (N : NormData α θ)

private theorem source_injective : Function.Injective N.chart.sourceT := by
  let : IsClosedImmersion N.chart.P.inclusion.hom.hom.left := N.chart.P.isMaximalTorus.2.1
  intro x y h
  apply Over.OverMorphism.ext
  apply (cancel_mono N.chart.P.inclusion.hom.hom.left).mp
  exact congrArg Over.Hom.left h

private theorem has_lift (z : centralPoints G) :
    ∃ t, N.chart.sourceT t = baseChangeBasePoint (toAlgebraicClosure F) G z.val := by
  have h := center_le_torusCentralizer N.chart.P.inclusion _ (centralBase z.property)
  rw [maximalTorusCentralizer _ _ N.chart.P.isConnectedReductive _ _ N.chart.P.isMaximalTorus] at h
  exact SubgroupFunctor.mem_range.mp h

private theorem norm_exists :
    ∃! n : centralPoints G →* rationalPoints ((GroupScheme.baseChange (toAlgebraicClosure F)).obj H),
      ∀ z q, Image N z q ↔ n z = q := by
  choose t ht using has_lift N
  let lift : centralPoints G →* rationalPoints N.chart.P.torus.toGrp :=
    { toFun := t
      map_one' := by
        apply source_injective N
        rw [ht, map_one, Subgroup.coe_one, baseChangeBasePoint, constantPoint_one, map_one]
      map_mul' := by
        intro x y
        apply source_injective N
        rw [ht, map_mul, ht, ht, Subgroup.coe_mul, mulBase] }
  let n := (N.chart.targetT.comp N.chart.ξPoints).comp lift
  have eq (z q) : Image N z q ↔ n z = q := by
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [source_injective N (hs.trans (ht z).symm)]
      rfl
    · rintro rfl
      exact ⟨t z, ht z, rfl⟩
  refine ⟨n, eq, fun n' hn' => MonoidHom.ext fun z => ?_⟩
  exact (hn' z _).mp ((eq z _).mpr rfl)

private theorem translate (E : Auxiliary θ φ) (z : centralPoints G) (w : centralPoints J)
    (h : Linked N E z w) :
    (∀ δ p, N.Related (E.project w.val * δ) (z.val * p) ↔ N.Related δ p) ∧
    (∀ δ, N.Strong (E.project w.val * δ) ↔ N.Strong δ) ∧
    (∀ δ, regular φ w δ ∈ N.rows E ↔ δ ∈ N.rows E) ∧
    ∀ δ p, z.val * p ∈ N.locus E (regular φ w δ) ↔ p ∈ N.locus E δ := by
  obtain ⟨t, hs, ht⟩ := h
  have hz := centralBase z.property
  have hw := centralBase (projectCentral E w)
  have rel (δ p) : N.Related (E.project w.val * δ) (z.val * p) ↔ N.Related δ p := by
    rw [NormData.Related, mulBase, mulBase]
    exact related_iff N.chart hz hw t hs ht _ _
  have strong (δ) : N.Strong (E.project w.val * δ) ↔ N.Strong δ := by
    rw [NormData.Strong, mulBase]
    exact strong_iff N.chart hz hw t hs ht _
  have rows (δ) : regular φ w δ ∈ N.rows E ↔ δ ∈ N.rows E := by
    change N.Strong (E.project (w.val * δ.val)) ↔ N.Strong (E.project δ.val)
    rw [map_mul, strong]
  refine ⟨rel, strong, rows, fun δ p => ?_⟩
  simp only [NormData.locus, Set.mem_ofPred_eq, rows, regularModel_mul α z.property,
    CentralTranslation.regular_val, map_mul, rel]

end

/-- The geometric norm identifies translated loci, and invariant relative factors
give compatible translations with multiplicative archimedean scalars. -/
theorem centralNorm : CentralNormStatement.{u,v} := by
  refine ⟨fun N => norm_exists N, fun N E z w => translate N E z w, ?_, ?_⟩
  · intro F _ _ _ _ X Y A z w h
    obtain ⟨_, _, rows, locus⟩ := translate A.N Y.E z w h
    exact ⟨fun hr => ⟨fun δ => (rows δ).mpr, fun δ _ => locus δ, hr⟩, fun hc => hc.relative⟩
  · intro F _ G H J _ _ α θ φ N E b I _ z w linked hr
    have each (i : I) := translate N E (z i) (w i) (linked i)
    have hs (i : I) (δ) := (each i).2.2.1 δ
    have hl (i : I) (δ) := (each i).2.2.2 δ
    rcases isEmpty_or_nonempty (N.Pairs E) with empty | hn
    · refine ⟨1, ?_, fun _ => rfl, fun hn => (not_nonempty_iff.mpr empty hn).elim⟩
      exact fun i => ⟨fun δ => (hs i δ).mpr, fun δ _ => hl i δ, fun p => isEmptyElim p⟩
    obtain ⟨x⟩ := hn
    choose a ha using fun i => ArchIntegrals.Central.exists_compatible N b (z i) (w i)
      (fun δ => (hs i δ).mpr) (fun δ _ => hl i δ) (hr i)
    have comp (i j : I) : ((ha i).pair ((ha j).pair x)).val =
        (regular φ (w (i * j)) x.val.1, (z (i * j)).val * x.val.2) := by
      apply Prod.ext
      · apply Subtype.ext
        change (w i).val * ((w j).val * x.val.1.val) = (w (i * j)).val * x.val.1.val
        rw [map_mul, Subgroup.coe_mul, mul_assoc]
      · change (z i).val * ((z j).val * x.val.2) = (z (i * j)).val * x.val.2
        rw [map_mul, Subgroup.coe_mul, mul_assoc]
    have mult (i j : I) : a (i * j) = a i * a j := by
      apply mul_right_cancel (b := b x)
      rw [← (ha (i * j)).factor x _ (comp i j), (ha i).factor _ _ rfl,
        (ha j).factor x _ rfl, mul_assoc]
    let m : I →* ℂˣ := MonoidHom.mk' a mult
    refine ⟨m, ha, fun h => (h.false x).elim, fun _ m' hm' => ?_⟩
    apply MonoidHom.ext
    intro i
    apply mul_right_cancel (b := b x)
    exact ((hm' i).factor x ((ha i).pair x) rfl).symm.trans ((ha i).factor x _ rfl)

end Langlands.Endoscopy.Transfer.CentralNorm
