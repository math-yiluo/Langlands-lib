import Langlands.Representation.Homological.RegularEvaluation
import Langlands.Representation.Jacquet.SmallFixedVectorGenerator
import Langlands.Representation.Compact.SurjectivityProof

/-! # Inversion biduality for finitely generated projectives -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidAlgebra
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.GroupAction
open Langlands.Jacquet Langlands.Shimura.LevelHecke Langlands.Hecke.TestFunction
universe u v w

namespace Langlands.SmoothRep
namespace RegularDuality

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private abbrev P (K : OpenSubgroup G) : SmoothRep.{0,u,max u v} ℂ G :=
  smallFixedVectorGenerator K

private abbrev D (X : SmoothRep.{0,u,max u v} ℂ G) := (regularHom.{u,v} G).obj (op X)

section Generator
variable (K : OpenSubgroup G)

private abbrev base : P.{u,v} K := smallFixedVectorUnit K

private theorem base_ext {V : Type w} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {a b : (P.{u,v} K).representation.IntertwiningMap ρ}
    (h : a (base K) = b (base K)) : a = b := by
  have he : fixedVectorsMap a K.toSubgroup (smallFixedVectorUnit K) =
      fixedVectorsMap b K.toSubgroup (smallFixedVectorUnit K) := Subtype.ext h
  exact (smallFixedVectorLift_eval K ρ a).symm.trans
    ((congrArg (smallFixedVectorLift K ρ) he).trans (smallFixedVectorLift_eval K ρ b))

private abbrev fixedIndicator (hK : IsCompact (K : Set G)) : fixedVectors leftTests K.toSubgroup :=
  ⟨subgroupIndicator K hK, fun k =>
    Hecke.TestFunction.ext ((subgroupIndicator_mem K hK).1 k⁻¹)⟩

/-- Lift the subgroup indicator first in one variable, then in the other. -/
private theorem exists_pairing (hK : IsCompact (K : Set G)) :
    ∃ a : P.{u,v} K ⟶ D.{u,v} (P K),
      regularHomVal _ (hom a (base K)) (base K) = subgroupIndicator K hK := by
  let z := fixedIndicator K hK
  let b : (P.{u,v} K).representation.IntertwiningMap leftTests := smallFixedVectorLift K leftTests z
  have hb : b (base K) = subgroupIndicator K hK := smallFixedVectorLift_unit K leftTests z
  have hk : b ∈ fixedVectors (regularHomAction (P K)) K.toSubgroup := by
    intro k
    apply base_ext K
    change rightTests (k : G) (b (base K)) = b (base K)
    rw [hb]
    exact Hecke.TestFunction.ext fun x => (rightTests_apply _ _ _).trans
      ((subgroupIndicator_mem K hK).2 k x)
  let y : D.{u,v} (P K) := ⟨b, K, hk⟩
  let z' : fixedVectors (D.{u,v} (P K)).representation K.toSubgroup :=
    ⟨y, fun k => Subtype.ext (hk k)⟩
  refine ⟨ofHom (smallFixedVectorLift K (D.{u,v} (P K)).representation z'), ?_⟩
  rw [hom_ofHom, base, smallFixedVectorLift_unit]
  exact hb

variable (hK : IsCompact (K : Set G)) (a : P.{u,v} K ⟶ D.{u,v} (P K))
    (ha : regularHomVal _ (hom a (base K)) (base K) = subgroupIndicator K hK)

include ha in
private theorem transpose_pairing :
    (regularEvaluation.{u,v} G).app (P K) ≫ (regularHom G).map a.op = a := by
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  apply base_ext K
  apply Subtype.ext
  apply base_ext K
  change inversionTests (regularHomVal _ (hom a (base K)) (base K)) =
    regularHomVal _ (hom a (base K)) (base K)
  rw [ha]
  apply Hecke.TestFunction.ext
  intro x
  classical
  simp only [inversionTests_apply, subgroupIndicator_apply, Set.indicator_apply]
  congr 1
  exact propext K.toSubgroup.inv_mem_iff

include ha in
private theorem pairing_coeff (b : G ⧸ K.toSubgroup →₀ ℂ) (x : G) :
    regularHomVal _ (hom a (base K)) (smallFixedVectorCarrierEquiv K b) x =
      b (x : G ⧸ K.toSubgroup) := by
  classical
  let t := regularHomVal _ (hom a (base K))
  let z := fixedIndicator K hK
  have ht : fixedVectorsMap t K.toSubgroup (smallFixedVectorUnit K) = z := Subtype.ext ha
  change t _ x = _
  rw [← smallFixedVectorLift_eval K leftTests t, ht]
  change frobenius leftTests z ((smallFixedVectorCarrierEquiv K).symm
    (smallFixedVectorCarrierEquiv K b)) x = _
  rw [LinearEquiv.symm_apply_apply]
  induction b using Finsupp.induction_linear with
  | zero => rw [map_zero]; rfl
  | add b c hb hc =>
    rw [map_add]
    exact congrArg₂ (· + ·) hb hc
  | single q c =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [frobenius_apply, Finsupp.linearCombination_single, cosetVector_mk, Finsupp.single_apply]
    change c * subgroupIndicator K hK (g⁻¹ * x) = _
    by_cases h : g⁻¹ * x ∈ K.toSubgroup
    · rw [ite_eq_left (QuotientGroup.eq.mpr h), subgroupIndicator_apply,
        Set.indicator_of_mem (s := (K : Set G)) h, mul_one]
    · rw [ite_eq_right (mt QuotientGroup.eq.mp h), subgroupIndicator_apply,
        Set.indicator_of_notMem (s := (K : Set G)) h, mul_zero]

include ha in
private theorem pairing_value (b : G ⧸ K.toSubgroup →₀ ℂ) (x : G) :
    regularHomVal _ (hom a (smallFixedVectorCarrierEquiv K b)) (base K) x⁻¹ =
      b (x : G ⧸ K.toSubgroup) := by
  rw [← transpose_pairing K hK a ha]
  change inversionTests (regularHomVal _ (hom a (base K)) (smallFixedVectorCarrierEquiv K b)) x⁻¹ = _
  rw [inversionTests_apply, inv_inv, pairing_coeff K hK a ha]

include ha in
private theorem pairing_mono : Mono a := by
  apply (mono_iff_injective a).mpr
  intro y z h
  obtain ⟨b, rfl⟩ := (smallFixedVectorCarrierEquiv K).surjective y
  obtain ⟨c, rfl⟩ := (smallFixedVectorCarrierEquiv K).surjective z
  apply congrArg (smallFixedVectorCarrierEquiv K)
  apply Finsupp.ext
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [← pairing_value K hK a ha b x, ← pairing_value K hK a ha c x, h]

/-- A left invariant test becomes a finite coset function under inversion. -/
private theorem finite_coefficients (f : SchwartzBruhat G)
    (hf : f ∈ fixedVectors leftTests K.toSubgroup) :
    ∃ b : G ⧸ K.toSubgroup →₀ ℂ, ∀ x : G, b (x : G ⧸ K.toSubgroup) = f x⁻¹ := by
  let t := inversionTests f
  have hfin : (Function.support fun q : G ⧸ K.toSubgroup => t q.out).Finite := by
    have hc := (isCompact_support t).image (QuotientGroup.continuous_mk (N := K.toSubgroup))
    exact hc.finite_of_discrete.subset fun q hq => ⟨q.out, hq, QuotientGroup.out_eq' q⟩
  refine ⟨Finsupp.ofSupportFinite _ hfin, fun x => ?_⟩
  let y := Quotient.out (x : G ⧸ K.toSubgroup)
  have hk : x⁻¹ * y ∈ K :=
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (x : G ⧸ K.toSubgroup)).symm
  have he : rightTests (x⁻¹ * y) t = t := by
    unfold t
    rw [← inversionTests_leftTests]
    exact congrArg inversionTests (hf ⟨_, hk⟩)
  change t y = t x
  have hh := congrArg (fun r : SchwartzBruhat G => r x) he
  simpa only [rightTests_apply, mul_inv_cancel_left] using hh

include ha in
private theorem pairing_epi : Epi a := by
  apply (epi_iff_surjective a).mpr
  intro f
  obtain ⟨b, hb⟩ := finite_coefficients K (regularHomVal _ f (base K))
    (fixedVectorsMap (regularHomVal _ f) K.toSubgroup (smallFixedVectorUnit K)).property
  refine ⟨smallFixedVectorCarrierEquiv K b, Subtype.ext ?_⟩
  apply base_ext K
  apply Hecke.TestFunction.ext
  intro x
  simpa only [inv_inv] using (pairing_value K hK a ha b x⁻¹).trans (hb x⁻¹)

private theorem generator_duality (hK : IsCompact (K : Set G)) :
    Nonempty (P.{u,v} K ≅ D.{u,v} (P K)) ∧ IsIso ((regularEvaluation.{u,v} G).app (P K)) := by
  obtain ⟨b, hb⟩ := exists_pairing.{u,v} K hK
  have : Mono b := pairing_mono K hK b hb
  have : Epi b := pairing_epi K hK b hb
  have : IsIso b := isIso_of_mono_of_epi b
  exact ⟨⟨asIso b⟩, IsIso.of_isIso_fac_right (transpose_pairing K hK b hb)⟩

private theorem map_from_base (X : SmoothRep.{0,u,max u v} ℂ G) (x : X)
    (hx : x ∈ fixedVectors X.representation K.toSubgroup) :
    ∃ f : P.{u,v} K ⟶ X, hom f (base K) = x :=
  ⟨ofHom (smallFixedVectorLift K X.representation ⟨x, hx⟩),
    smallFixedVectorLift_unit K X.representation ⟨x, hx⟩⟩

private theorem generator_projective (hK : IsCompact (K : Set G)) :
    Projective (P.{u,v} K) where
  factors {Y Z} f r hr := by
    obtain ⟨y, hy⟩ := Compact.fixedVectorSurjectivity G Y Z Y.representation Z.representation
      Y.isSmooth Z.isSmooth K hK (hom r) ((epi_iff_surjective r).mp hr)
      (fixedVectorsMap (hom f) K.toSubgroup (smallFixedVectorUnit K))
    obtain ⟨t, ht⟩ := map_from_base K Y y y.property
    refine ⟨t, ?_⟩
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply base_ext K
    change hom r (hom t (base K)) = hom f (base K)
    rw [ht]
    exact congrArg Subtype.val hy

end Generator

/-- Split the cover indexed by all vectors. Finite generation reduces the
section to a finite sum of components. -/
private theorem decompose [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (X : SmoothRep.{0,u,max u v} ℂ G) [Projective X] [Module.Finite ℂ[G] X.representation.asModule] :
    ∃ (K : X → OpenSubgroup G) (s : Finset X) (p : ∀ x, X ⟶ P.{u,v} (K x))
      (q : ∀ x, P.{u,v} (K x) ⟶ X), (∀ x, IsCompact (K x : Set G)) ∧
        ∑ x ∈ s, p x ≫ q x = 𝟙 X := by
  classical
  have cover (x : X) : ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
      ∃ q : P.{u,v} K ⟶ X, hom q (base K) = x := by
    obtain ⟨U, hU⟩ := X.isSmooth x
    obtain ⟨K, hKU, hK, -⟩ := commonCompactOpenBiInvariance G ∅ U
    exact ⟨K, hK, map_from_base K X x fun k => hU ⟨k.val, hKU k.property⟩⟩
  choose K hK q hq using cover
  let A (x : X) := P.{u,v} (K x)
  let r : directSum A ⟶ X := (directSumIsColimit A).desc (Cofan.mk X q)
  have hr (x : X) : directSumι A x ≫ r = q x := (directSumIsColimit A).fac (Cofan.mk X q) ⟨x⟩
  have : Epi r := by
    apply (epi_iff_surjective r).mpr
    intro x
    refine ⟨hom (directSumι A x) (base (K x)), ?_⟩
    change hom (directSumι A x ≫ r) _ = _
    rw [hr, hq]
  let t := Projective.factorThru (𝟙 X) r
  obtain ⟨s, -, hsum⟩ := finite_decomposition_hom_directSum A X t
  refine ⟨K, s, fun x => t ≫ directSumπ A x, q, hK, ?_⟩
  have ht : t ≫ r = 𝟙 X := Projective.factorThru_comp (𝟙 X) r
  rw [hsum, Preadditive.sum_comp] at ht
  simpa only [Category.assoc, hr] using ht

/-- Invertibility of a natural map into an additive endofunctor passes
to retracts of finite sums. -/
private theorem isIso_of_sum {C : Type*} [Category* C] [Preadditive C]
    {T : C ⥤ C} [T.Additive] (η : 𝟭 C ⟶ T)
    {I : Type*} (s : Finset I) (A : I → C) (X : C)
    (p : ∀ i, X ⟶ A i) (q : ∀ i, A i ⟶ X)
    (hs : ∑ i ∈ s, p i ≫ q i = 𝟙 X) (h : ∀ i, IsIso (η.app (A i))) :
    IsIso (η.app X) := by
  refine ⟨∑ i ∈ s, T.map (p i) ≫ inv (η.app (A i)) ≫ q i, ?_, ?_⟩
  · rw [Preadditive.comp_sum]
    apply Eq.trans _ hs
    apply Finset.sum_congr rfl
    intro i _
    rw [← Category.assoc, ← η.naturality, Category.assoc, IsIso.hom_inv_id_assoc]
    rfl
  · rw [Preadditive.sum_comp, ← T.map_id, ← hs, Functor.map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hq : q i ≫ η.app X = η.app (A i) ≫ T.map (q i) := η.naturality (q i)
    rw [Category.assoc, Category.assoc, hq, IsIso.inv_hom_id_assoc, Functor.map_comp]

omit [IsTopologicalGroup G] in
/-- An identity decomposing through finitely many finite projectives gives
both the lifting property and a finite sum of finitely generated images. -/
private theorem finite_projective_of_sum {I : Type*} (s : Finset I)
    (A : I → SmoothRep.{0,u,w} ℂ G) (X : SmoothRep.{0,u,w} ℂ G)
    (p : ∀ i, X ⟶ A i) (q : ∀ i, A i ⟶ X)
    (hs : ∑ i ∈ s, p i ≫ q i = 𝟙 X) (hp : ∀ i, Projective (A i))
    (hf : ∀ i, Module.Finite ℂ[G] (A i).representation.asModule) :
    Projective X ∧ Module.Finite ℂ[G] X.representation.asModule := by
  constructor
  · constructor
    intro Y Z f g hg
    refine ⟨∑ i ∈ s, p i ≫ Projective.factorThru (q i ≫ f) g, ?_⟩
    rw [Preadditive.sum_comp]
    simp_rw [Category.assoc, Projective.factorThru_comp, ← Category.assoc]
    rw [← Preadditive.sum_comp, hs, Category.id_comp]
  · let N (i : I) := LinearMap.range
      (Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom (q i)))
    have htop : (⨆ i ∈ s, N i) = ⊤ := by
      apply top_unique
      intro x _
      let e : (X ⟶ X) →+ X.representation.asModule :=
        AddMonoidHom.mk' (fun f => X.representation.asModuleEquiv.symm
          (hom f (X.representation.asModuleEquiv x))) (fun _ _ => rfl)
      change e (𝟙 X) ∈ _
      rw [← hs, map_sum]
      apply Submodule.sum_mem
      intro i hi
      exact (le_iSup₂_of_le i hi le_rfl : N i ≤ ⨆ j ∈ s, N j)
        (show e (p i ≫ q i) ∈ N i from ⟨(A i).representation.asModuleEquiv.symm
          (hom (p i) (X.representation.asModuleEquiv x)), rfl⟩)
    apply Module.Finite.of_fg_top
    rw [← htop]
    exact Submodule.fg_biSup s N fun i _ => Submodule.fg_range _

/-- Transport a factorization of the identity along an additive contravariant functor
which takes the given summands to isomorphic copies of themselves. -/
private theorem dual_sum {C : Type*} [Category* C] [Preadditive C]
    (T : Cᵒᵖ ⥤ C) [T.Additive] {I : Type*} (s : Finset I) (A : I → C) (X : C)
    (p : ∀ i, X ⟶ A i) (q : ∀ i, A i ⟶ X)
    (hs : ∑ i ∈ s, p i ≫ q i = 𝟙 X) (e : ∀ i, A i ≅ T.obj (op (A i))) :
    ∑ i ∈ s, (T.map (q i).op ≫ (e i).inv) ≫ ((e i).hom ≫ T.map (p i).op) =
      𝟙 (T.obj (op X)) := by
  have h := congrArg (fun f : X ⟶ X => T.map f.op) hs
  simp only [op_sum, Functor.map_sum, op_comp, Functor.map_comp, op_id] at h
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using h.trans (T.map_id (op X))

end RegularDuality
open RegularDuality

/-- Smooth regular Hom preserves finite projectives. The canonical evaluation
by inversion is invertible on every such projective. -/
theorem regularProjectiveDuality : RegularProjectiveDualityStatement.{u,v} := by
  intro G _ _ _ _ _ _ X hX hf
  obtain ⟨K, s, p, q, hK, hs⟩ := decompose.{u,v} X
  let A (i : X) := P.{u,v} (K i)
  have hp : ∀ i, Projective (A i) := fun i => generator_projective.{u,v} (K i) (hK i)
  have hd := fun i => generator_duality.{u,v} (K i) (hK i)
  let e (i : X) := Classical.choice (hd i).1
  have hdual := dual_sum (regularHom.{u,v} G) s A X p q hs e
  obtain ⟨hp', hf'⟩ := finite_projective_of_sum s A _ _ _ hdual hp
    (fun i => smallFixedVectorGenerator_finite.{u,max u v} (K i))
  exact ⟨hp', hf', isIso_of_sum (regularEvaluation G) s A X p q hs (fun i => (hd i).2)⟩

end Langlands.SmoothRep
