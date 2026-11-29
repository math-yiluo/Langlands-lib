import Langlands.Representation.Category.ContragredientAdjunction
import Langlands.Representation.Category.ExactFunctor
import Langlands.Representation.Category.SmoothCoproducts
import Langlands.Representation.CuspidalSupport.BernsteinCuspFunctorProperties
import Langlands.Representation.Jacquet.SmallFixedVectorGenerator
import Langlands.Representation.Compact.ProjectionProof
import Langlands.Representation.Compact.SurjectivityProof
import Langlands.Representation.Smooth.Contragredient.ExactProof
import Mathlib.CategoryTheory.Abelian.Injective.Basic
import Mathlib.CategoryTheory.Abelian.Projective.Basic

/-! # Projectivity of finitely presented smooth representations from smooth duals -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open Langlands.Compact
open scoped BigOperators

namespace Langlands.SmoothRep

universe uG uV uI

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Smooth contragredients of projective complex representations are injective. -/
theorem injective_contragredient_of_projective (P : SmoothRep.{0, uG, uV} ℂ G)
    [Projective P] (hcof : CompactOpenCofinal G) : Injective P.contragredient := by
  let D := contragredientFunctor.{0, uG, uV} (R := ℂ) (G := G)
  have : D.rightOp.PreservesMonomorphisms := ⟨fun {A B} f hf => by
    have h := (mono_iff_injective f).mp hf
    have he : Epi (contragredientHom f) := (epi_iff_surjective _).mpr
      (contragredientMap_surjective_of_injective_of_compact_cofinal hcof
        A.isSmooth B.isSmooth (hom f) h)
    change Mono (contragredientHom f).op
    infer_instance⟩
  exact (contragredientAdjunction (R := ℂ) (G := G)).map_injective (Opposite.op P)
    inferInstance

private theorem eval_averaging_of_fixed {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsSmooth ρ) (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) (ξ : V →ₗ[ℂ] ℂ)
    (hξ : ∀ k : K, ∀ v, ξ (ρ k.val v) = ξ v) (v : V) :
    ξ (Compact.averageMap ρ hρ K hK v) = ξ v := by
  classical
  let τ := ρ.comp K.toSubgroup.subtype
  let : Finite (orbit τ v) := Compact.finite_orbit_of_smooth ρ hρ K hK v
  let := Fintype.ofFinite (orbit τ v)
  have hx (x : orbit τ v) : ξ x.val = ξ v := by
    obtain ⟨k, hk⟩ := x.property
    exact (congrArg ξ hk).symm.trans (hξ k v)
  have hc : (Fintype.card (orbit τ v) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  change ξ (Compact.orbitMean τ v) = ξ v
  rw [Compact.orbitMean_eq_finiteMean]
  change ξ ((Fintype.card (orbit τ v) : ℂ)⁻¹ • ∑ x : orbit τ v, x.val) = ξ v
  rw [map_smul, map_sum]
  simp only [hx, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

private theorem exists_fixed_pairing_agreement
    (A : SmoothRep.{0, uG, uV} ℂ G) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (x : fixedVectors A.contragredient.contragredient.representation K.toSubgroup)
    {I : Type uI} [Fintype I] (φ : I → A.contragredient) :
    ∃ v : fixedVectors A.representation K.toSubgroup, ∀ i, (φ i).val v = x.val.val (φ i) := by
  let E : fixedVectors A.representation K.toSubgroup →ₗ[ℂ] (I → ℂ) :=
    LinearMap.pi fun i => (φ i).val.comp (fixedVectors A.representation K.toSubgroup).subtype
  let w : I → ℂ := fun i => x.val.val (φ i)
  have hw : w ∈ LinearMap.range E := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (LinearMap.range E) w).mp
    intro ψ hψ
    classical
    let d (i : I) := ψ (Pi.single i (1 : ℂ))
    have eval (z : I → ℂ) : ψ z = ∑ i, d i * z i := by
      calc
        ψ z = ψ (∑ i, Pi.single i (z i)) :=
          congrArg ψ (LinearMap.sum_single_apply (fun _ : I => ℂ) z).symm
        _ = _ := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          have hs : Pi.single i (z i) = z i • Pi.single i (1 : ℂ) := by
            rw [← Pi.single_smul, smul_eq_mul, mul_one]
          rw [hs, map_smul, smul_eq_mul, mul_comm]
    let Φ : A.contragredient := ∑ i, d i • φ i
    have hΦ (v : fixedVectors A.representation K.toSubgroup) : Φ.val v = ψ (E v) := by
      rw [eval]
      let ev : A.contragredient →ₗ[ℂ] ℂ := (smoothDualPairing A.representation).flip v
      change ev (∑ i, d i • φ i) = _
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
    let p := Compact.averageMap A.contragredient.representation A.contragredient.isSmooth K hK
    have hp : p Φ ∈ fixedVectors A.contragredient.representation K.toSubgroup :=
      Compact.averageMap_mem_fixedVectors _ _ K hK Φ
    have hz : p Φ = 0 := by
      let ℓ : fixedVectors A.contragredient.representation K.toSubgroup := ⟨p Φ, hp⟩
      suffices ℓ = 0 from congrArg Subtype.val this
      apply (smoothDualFixedRestriction_bijective A.representation A.isSmooth K hK).1
      ext v
      have hℓ : (p Φ).val v = Φ.val v :=
        eval_averaging_of_fixed A.contragredient.representation A.contragredient.isSmooth K hK
          (smoothDualPairing A.representation |>.flip v) (by
            intro k χ
            change χ.val (A.representation k.val⁻¹ v) = χ.val v
            rw [show A.representation k.val⁻¹ v = v from v.property k⁻¹]) Φ
      change (p Φ).val v = 0
      rw [hℓ, hΦ]
      rw [Submodule.mem_dualAnnihilator] at hψ
      exact hψ (E v) (LinearMap.mem_range_self E v)
    have hEval : x.val.val (p Φ) = x.val.val Φ :=
      eval_averaging_of_fixed A.contragredient.representation A.contragredient.isSmooth K hK
        x.val.val (by
          intro k χ
          have h := congrArg (fun (ℓ : A.contragredient.contragredient) => ℓ.val χ) (x.property k⁻¹)
          change x.val.val (A.contragredient.representation ((k⁻¹ : K).val)⁻¹ χ) = _ at h
          simpa only [InvMemClass.coe_inv, inv_inv] using h) Φ
    rw [eval, ← show x.val.val Φ = ∑ i, d i * w i by simp [Φ, w], ← hEval, hz, map_zero]
  obtain ⟨v, hv⟩ := hw
  exact ⟨v, fun i => congrFun hv i⟩

omit [IsTopologicalGroup G] in
private theorem exists_compactOpen_fixed
    (hcof : CompactOpenCofinal G) (B : SmoothRep.{0, uG, uV} ℂ G) (v : B) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ v ∈ fixedVectors B.representation K.toSubgroup := by
  obtain ⟨U, hU⟩ := B.isSmooth v
  obtain ⟨K, hK, hKU⟩ := hcof U
  exact ⟨K, hK, fun k => hU ⟨k.val, hKU k.property⟩⟩

section CompactFamily

open Jacquet

variable {I : Type uV} [DecidableEq I] (K : I → OpenSubgroup G)

private abbrev compactFamilyAt (i : I) : SmoothRep.{0, uG, max uG uV} ℂ G :=
  smallFixedVectorGenerator (K i)

private abbrev compactFamily : SmoothRep.{0, uG, max uG uV} ℂ G :=
  directSum (compactFamilyAt K)

private def compactFamilyUnit (i : I) :
    fixedVectors (compactFamily K).representation (K i).toSubgroup :=
  fixedVectorsMap (hom (directSumι (compactFamilyAt K) i)) (K i).toSubgroup
    (smallFixedVectorUnit (K i))

private def compactFamilyMap (B : SmoothRep.{0, uG, max uG uV} ℂ G)
    (v : ∀ i, fixedVectors B.representation (K i).toSubgroup) : compactFamily K ⟶ B :=
  (directSumIsColimit (compactFamilyAt K)).desc
    (Cofan.mk B (fun i => ofHom (smallFixedVectorLift (K i) B.representation (v i))))

private theorem compactFamilyMap_unit (B : SmoothRep.{0, uG, max uG uV} ℂ G)
    (v : ∀ i, fixedVectors B.representation (K i).toSubgroup) (i : I) :
    hom (compactFamilyMap K B v) (compactFamilyUnit K i) = v i := by
  change hom (directSumι (compactFamilyAt K) i ≫ compactFamilyMap K B v)
    (smallFixedVectorUnit (K i)) = v i
  have h := (directSumIsColimit (compactFamilyAt K)).fac
    (Cofan.mk B (fun j => ofHom (smallFixedVectorLift (K j) B.representation (v j))))
    (Discrete.mk i)
  change directSumι (compactFamilyAt K) i ≫ compactFamilyMap K B v =
    ofHom (smallFixedVectorLift (K i) B.representation (v i)) at h
  rw [h]
  exact smallFixedVectorLift_unit (K i) B.representation (v i)

private theorem compactFamilyUnit_generates (S : Subrepresentation (compactFamily K).representation)
    (hS : ∀ i, (compactFamilyUnit K i).val ∈ S) : S = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using DirectSum.induction_on with
  | zero => exact S.toSubmodule.zero_mem
  | add x y hx hy => exact S.toSubmodule.add_mem hx hy
  | of i v =>
      let a := hom (directSumι (compactFamilyAt K) i)
      let P : Subrepresentation (compactFamilyAt K i).representation :=
        { toSubmodule := S.toSubmodule.comap a.toLinearMap
          apply_mem_toSubmodule := fun g w hw => by
            change a ((compactFamilyAt K i).representation g w) ∈ S
            rw [a.isIntertwining]
            exact S.apply_mem_toSubmodule g hw }
      have hP : P = ⊤ := smallFixedVectorUnit_generates (K i) P (hS i)
      change v ∈ P
      rw [hP]
      trivial

set_option maxHeartbeats 800000 in
private theorem exists_hom_pairing_agreement (hK : ∀ i, IsCompact (K i : Set G))
    (B : SmoothRep.{0, uG, max uG uV} ℂ G)
    (f : compactFamily K ⟶ B.contragredient.contragredient)
    {J : Type uI} [Fintype J] (w : J → compactFamily K) (φ : J → B.contragredient) :
    ∃ g : compactFamily K ⟶ B, ∀ j, (φ j).val (hom g (w j)) = (hom f (w j)).val (φ j) := by
  classical
  let Good (x : compactFamily K) : Prop :=
    ∀ χ : B.contragredient, ∃ T : I → Finset B.contragredient,
      ∀ g : compactFamily K ⟶ B,
        (∀ i ψ, ψ ∈ T i →
          ψ.val (hom g (compactFamilyUnit K i)) = (hom f (compactFamilyUnit K i)).val ψ) →
        χ.val (hom g x) = (hom f x).val χ
  let S : Subrepresentation (compactFamily K).representation :=
    { toSubmodule :=
        { carrier := {x | Good x}
          zero_mem' := fun χ => ⟨fun _ => ∅, fun g _ => by simp only [map_zero]; rfl⟩
          add_mem' := by
            intro x y hx hy χ
            obtain ⟨Tx, hx'⟩ := hx χ
            obtain ⟨Ty, hy'⟩ := hy χ
            refine ⟨fun i => Tx i ∪ Ty i, fun g hg => ?_⟩
            rw [map_add (hom g), map_add (hom f)]
            change χ.val (hom g x + hom g y) = (hom f x).val χ + (hom f y).val χ
            rw [map_add, hx' g (fun i ψ h => hg i ψ (Finset.mem_union_left _ h)),
              hy' g (fun i ψ h => hg i ψ (Finset.mem_union_right _ h))]
          smul_mem' := by
            intro c x hx χ
            obtain ⟨Tx, hx'⟩ := hx χ
            refine ⟨Tx, fun g hg => ?_⟩
            rw [map_smul (hom g), map_smul (hom f)]
            change χ.val (c • hom g x) = c • (hom f x).val χ
            rw [map_smul, hx' g hg] }
      apply_mem_toSubmodule := by
        intro g x hx χ
        obtain ⟨Tx, hx'⟩ := hx (B.contragredient.representation g⁻¹ χ)
        refine ⟨Tx, fun b hb => ?_⟩
        rw [(hom b).isIntertwining, (hom f).isIntertwining]
        have h := hx' b hb
        change χ.val (B.representation (g⁻¹)⁻¹ (hom b x)) =
          (hom f x).val (B.contragredient.representation g⁻¹ χ) at h
        rw [inv_inv] at h
        exact h }
  have hS : S = ⊤ := compactFamilyUnit_generates K S fun i χ =>
    ⟨fun j => if j = i then {χ} else ∅, fun g hg => hg i χ (by simp)⟩
  have hgood (j : J) : Good (w j) := by
    change w j ∈ S
    rw [hS]
    trivial
  choose T hT using fun j => hgood j (φ j)
  let tests (i : I) : Finset B.contragredient := Finset.univ.biUnion (fun j => T j i)
  let x (i : I) := fixedVectorsMap (hom f) (K i).toSubgroup (compactFamilyUnit K i)
  choose v hv using fun i => exists_fixed_pairing_agreement B (K i) (hK i) (x i)
    (fun ψ : tests i => ψ.val)
  let g := compactFamilyMap K B v
  refine ⟨g, fun j => hT j g fun i ψ hψ => ?_⟩
  change ψ.val (hom (compactFamilyMap K B v) (compactFamilyUnit K i)) = _
  rw [compactFamilyMap_unit]
  exact hv i ⟨ψ, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hψ⟩⟩

set_option maxHeartbeats 800000 in
private theorem exists_retraction_of_bidual
    (hcof : CompactOpenCofinal G) (hK : ∀ i, IsCompact (K i : Set G))
    (A : SmoothRep.{0, uG, max uG uV} ℂ G)
    (hA : Module.Finite (MonoidAlgebra ℂ G) A.representation.asModule)
    (a : A ⟶ compactFamily K) (f : compactFamily K ⟶ A.contragredient.contragredient)
    (hf : a ≫ f = bidualHom A) : ∃ g : compactFamily K ⟶ A, a ≫ g = 𝟙 A := by
  classical
  obtain ⟨s, hs⟩ := hA.fg_top
  let v (j : s) : A := A.representation.asModuleEquiv j.val
  choose L hL hv using fun j => exists_compactOpen_fixed hcof A (v j)
  let V (j : s) := fixedVectors A.representation (L j).toSubgroup
  let w (j : s) : V j := ⟨v j, hv j⟩
  let E : (compactFamily K ⟶ A) →ₗ[ℂ] (∀ j : s, V j) :=
    { toFun := fun g j => fixedVectorsMap (hom (a ≫ g)) (L j).toSubgroup (w j)
      map_add' := fun g t => by ext j; rfl
      map_smul' := fun c g => by ext j; rfl }
  have hw : w ∈ LinearMap.range E := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (LinearMap.range E) w).mp
    intro ψ hψ
    let ψj (j : s) : Module.Dual ℂ (V j) := ψ.comp (LinearMap.single ℂ (fun j => ↥(V j)) j)
    have eval (x : ∀ j : s, V j) : ψ x = ∑ j, ψj j (x j) := by
      calc
        ψ x = ψ (∑ j, Pi.single j (x j)) :=
          congrArg ψ (LinearMap.sum_single_apply (fun j => ↥(V j)) x).symm
        _ = _ := by rw [map_sum]; rfl
    choose ℓ hℓ using fun j =>
      (smoothDualFixedRestriction_bijective A.representation A.isSmooth (L j) (hL j)).2 (ψj j)
    have hEval (j : s) (x : V j) : (ℓ j).val.val x = ψj j x :=
      LinearMap.congr_fun (hℓ j) x
    obtain ⟨g, hg⟩ := exists_hom_pairing_agreement K hK A f
      (fun j : s => hom a (w j)) (fun j => (ℓ j).val)
    have htest (j : s) : ψj j (E g j) = ψj j (w j) := by
      rw [← hEval, ← hEval]
      change (ℓ j).val.val (hom g (hom a (w j))) = _
      rw [hg j]
      change (hom (a ≫ f) (w j)).val (ℓ j).val = _
      rw [hf]
      rfl
    have heq : ψ w = ψ (E g) := by
      rw [eval w, eval (E g)]
      simp only [htest]
    rw [heq]
    rw [Submodule.mem_dualAnnihilator] at hψ
    exact hψ _ (LinearMap.mem_range_self E g)
  obtain ⟨g, hg⟩ := hw
  refine ⟨g, hom_ext' ?_⟩
  apply (Representation.IntertwiningMap.equivLinearMapAsModule _ _).injective
  apply LinearMap.ext_on hs
  intro x hx
  apply A.representation.asModuleEquiv.injective
  exact congrArg Subtype.val (congrFun hg ⟨x, hx⟩)

private theorem compactFamily_projective (hK : ∀ i, IsCompact (K i : Set G)) :
    Projective (compactFamily K) where
  factors {Y Z} f q hq := by
    have hqs := (epi_iff_surjective q).mp hq
    choose v hv using fun i =>
      Langlands.Compact.fixedVectorSurjectivity G Y Z Y.representation Z.representation
        Y.isSmooth Z.isSmooth (K i) (hK i) (hom q) hqs
        (fixedVectorsMap (hom f) (K i).toSubgroup (compactFamilyUnit K i))
    let g := compactFamilyMap K Y v
    refine ⟨g, ?_⟩
    let d := g ≫ q - f
    have hd : (hom d).ker = ⊤ := compactFamilyUnit_generates K _ fun i => by
      change hom q (hom g (compactFamilyUnit K i)) - hom f (compactFamilyUnit K i) = 0
      rw [show hom g (compactFamilyUnit K i) = v i from compactFamilyMap_unit K Y v i]
      exact sub_eq_zero.mpr (congrArg Subtype.val (hv i))
    apply sub_eq_zero.mp
    apply hom_ext'
    ext x
    have h : x ∈ (hom d).ker := hd ▸ Submodule.mem_top
    exact h

private theorem compactFamily_finite [Fintype I] :
    Module.Finite (MonoidAlgebra ℂ G) (compactFamily K).representation.asModule := by
  classical
  let q (i : I) := (compactFamily K).representation.asModuleEquiv.symm (compactFamilyUnit K i)
  let S := Subrepresentation.ofSubmodule' (ρ := (compactFamily K).representation)
    (Submodule.span (MonoidAlgebra ℂ G) (↑(Finset.univ.image q) : Set _))
  have hS : S = ⊤ := compactFamilyUnit_generates K S fun i => by
    change q i ∈ Submodule.span (MonoidAlgebra ℂ G) (↑(Finset.univ.image q) : Set _)
    exact Submodule.subset_span (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  apply Module.Finite.of_fg_top
  exact ⟨Finset.univ.image q, congrArg Subrepresentation.asSubmodule hS⟩

private theorem exists_section_of_dual_injective
    (hcof : CompactOpenCofinal G) (hK : ∀ i, IsCompact (K i : Set G))
    (P : SmoothRep.{0, uG, max uG uV} ℂ G) [Injective P.contragredient]
    (q : compactFamily K ⟶ P) [Epi q]
    (hker : Module.Finite (MonoidAlgebra ℂ G) (kernel q).representation.asModule) :
    ∃ r : P ⟶ compactFamily K, r ≫ q = 𝟙 P := by
  let A := kernel q
  let a : A ⟶ compactFamily K := kernelι q
  have ha : Function.Injective (hom a) := (compactFamily K).subtype_injective (hom q).ker
  have hq := (epi_iff_surjective q).mp inferInstance
  have hex : Function.Exact (hom a) (hom q) :=
    (LinearMap.exact_iff (f := (hom a).toLinearMap) (g := (hom q).toLinearMap)).mpr
      (Submodule.range_subtype _).symm
  obtain ⟨hdq, hexD, hda⟩ := smoothContragredientShortExact hcof
    A.representation (compactFamily K).representation P.representation A.isSmooth
    (compactFamily K).isSmooth (hom a) (hom q) ha hex hq
  let dq := contragredientHom q
  let da := contragredientHom a
  have hz : dq ≫ da = 0 := hom_ext'
    (Representation.IntertwiningMap.ext (LinearMap.ext hexD.apply_apply_eq_zero))
  let S := ShortComplex.mk dq da hz
  have hS : S.ShortExact := (CuspidalSupport.smoothShortComplex_shortExact_iff S).mpr
    ⟨hdq, hda, ((LinearMap.exact_iff (f := (hom dq).toLinearMap)
      (g := (hom da).toLinearMap)).mp hexD).symm⟩
  let s := hS.splittingOfInjective.s
  have hs : s ≫ da = 𝟙 _ := hS.splittingOfInjective.s_g
  let D := contragredientFunctor.{0, uG, max uG uV} (R := ℂ) (G := G)
  let f := bidualHom (compactFamily K) ≫ contragredientHom s
  have hf : a ≫ f = bidualHom A := by
    have hcomp : contragredientHom (s ≫ da) =
        contragredientHom da ≫ contragredientHom s := D.map_comp da.op s.op
    change a ≫ bidualHom (compactFamily K) ≫ contragredientHom s = _
    rw [← Category.assoc, bidualHom_naturality, Category.assoc, ← hcomp, hs]
    change bidualHom A ≫ D.map (𝟙 (Opposite.op A.contragredient)) = _
    exact (congrArg (fun t : A.contragredient.contragredient ⟶ _ => bidualHom A ≫ t)
      (D.map_id (Opposite.op A.contragredient))).trans (Category.comp_id _)
  obtain ⟨r, hr⟩ := exists_retraction_of_bidual K hcof hK A hker a f hf
  have hqa : a ≫ q = 0 := hom_ext'
    (Representation.IntertwiningMap.ext (LinearMap.ext hex.apply_apply_eq_zero))
  let S' := ShortComplex.mk a q hqa
  have hS' : S'.ShortExact := (CuspidalSupport.smoothShortComplex_shortExact_iff S').mpr
    ⟨ha, hq, Submodule.range_subtype _⟩
  let split := ShortComplex.Splitting.ofExactOfRetraction S' hS'.exact r hr hS'.epi_g
  exact ⟨split.s, split.s_g⟩

end CompactFamily

set_option maxHeartbeats 800000 in
/-- In a Noetherian smooth category, a finitely generated smooth representation is
projective if its smooth contragredient is injective. -/
theorem projective_of_finite_of_dual_injective
    (hcof : CompactOpenCofinal G)
    (hNoetherian : ∀ B : SmoothRep.{0, uG, max uG uV} ℂ G,
      Module.Finite (MonoidAlgebra ℂ G) B.representation.asModule →
      IsNoetherian (MonoidAlgebra ℂ G) B.representation.asModule)
    (P : SmoothRep.{0, uG, max uG uV} ℂ G)
    (hP : Module.Finite (MonoidAlgebra ℂ G) P.representation.asModule)
    [Injective P.contragredient] : Projective P := by
  classical
  obtain ⟨s, hs⟩ := hP.fg_top
  let v (i : s) : P := P.representation.asModuleEquiv i.val
  choose K hK hv using fun i => exists_compactOpen_fixed hcof P (v i)
  let q := compactFamilyMap K P (fun i => ⟨v i, hv i⟩)
  have hq : Epi q := by
    apply (epi_iff_surjective q).mpr
    let F := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom q)
    suffices h : Function.Surjective F from
      P.representation.asModuleEquiv.surjective.comp (h.comp
        (compactFamily K).representation.asModuleEquiv.symm.surjective)
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    intro x hx
    refine ⟨(compactFamily K).representation.asModuleEquiv.symm (compactFamilyUnit K ⟨x, hx⟩), ?_⟩
    apply P.representation.asModuleEquiv.injective
    exact compactFamilyMap_unit K P _ ⟨x, hx⟩
  have : IsNoetherian (MonoidAlgebra ℂ G) (compactFamily K).representation.asModule :=
    hNoetherian _ (compactFamily_finite K)
  have : IsNoetherian (MonoidAlgebra ℂ G) (kernel q).representation.asModule :=
    isNoetherian_of_injective
      (Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom (kernelι q)))
      ((compactFamily K).subtype_injective (hom q).ker)
  obtain ⟨r, hr⟩ := exists_section_of_dual_injective K hcof hK P q inferInstance
  have : Projective (compactFamily K) := compactFamily_projective K hK
  exact (⟨r, q, hr⟩ : Retract P (compactFamily K)).projective

end Langlands.SmoothRep
