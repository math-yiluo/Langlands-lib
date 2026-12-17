import Langlands.AlgebraicGeometry.FibrewiseNormalizationDefect
import Langlands.AlgebraicGeometry.NormalizationQuotient.Support
import StacksFrontier.AlgebraicGeometry.FlatBaseChange.Affine

/-! # Extension of scalars for global sections of the normalization quotient -/

noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open Langlands.Scheme.Modules
namespace Langlands.AlgebraicGeometry.DefectExtension
open Modules.DerivedSections
open Stacks.AlgebraicGeometry.SectionsBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

/-- Change both scalar rings in a base change comparison by isomorphisms. -/
private lemma change_rings {k l R S M N : Type u} [CommRing k] [CommRing l] [CommRing R]
    [CommRing S] [Algebra k l] [Algebra R S] [Algebra k R] [Algebra l S]
    [AddCommGroup M] [AddCommGroup N] [Module k M] [Module R M] [Module l N] [Module S N]
    (hk : Function.Surjective (algebraMap k R)) (hl : Function.Bijective (algebraMap l S))
    (he : ∀ a, algebraMap l S (algebraMap k l a) = algebraMap R S (algebraMap k R a))
    (hm : ∀ (a : k) (m : M), algebraMap k R a • m = a • m)
    (hn : ∀ (a : l) (n : N), algebraMap l S a • n = a • n)
    (e : S ⊗[R] M ≃ₗ[S] N) :
    ∃ E : l ⊗[k] M ≃ₗ[l] N, ∀ m, E (1 ⊗ₜ[k] m) = e (1 ⊗ₜ[R] m) := by
  let : Algebra k S := ((algebraMap l S).comp (algebraMap k l)).toAlgebra
  have : IsScalarTower k l S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq he
  have : IsScalarTower k R M := IsScalarTower.of_algebraMap_smul hm
  have : IsScalarTower l S N := IsScalarTower.of_algebraMap_smul hn
  have : TensorProduct.CompatibleSMul k R S M :=
    TensorProduct.CompatibleSMul.of_algebraMap_surjective _ _ hk
  let i : l ≃ₗ[l] S := LinearEquiv.ofBijective (Algebra.linearMap l S) hl
  let j : S ⊗[k] M ≃ₗ[S] S ⊗[R] M := TensorProduct.equivOfCompatibleSMul _ _ _ _ _
  refine ⟨(TensorProduct.AlgebraTensorModule.congr i (LinearEquiv.refl k M)).trans
    ((j.trans e).restrictScalars l), fun m ↦ ?_⟩
  change e (algebraMap l S 1 ⊗ₜ[R] m) = _
  rw [map_one]

variable {X X' Z Z' : Scheme.{u}} {p : X' ⟶ X} {q : Z' ⟶ Z}
    {ξ : Z ⟶ X} {ξ' : Z' ⟶ X'}

/-- The quotient transport for a cartesian square is adjoint to an isomorphism. -/
lemma quotient_iso [IsFinite ξ] (h : IsPullback q ξ' ξ p) :
    ∃ E : (Scheme.Modules.pullback p).obj (normalizationQuotient ξ) ≅ normalizationQuotient ξ',
      (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _ E.hom =
        normalizationQuotientTransport ξ' ξ p q h.w := by
  let i := Picard.StructureKernelFlatBaseChange.structurePushforwardBaseChangeIso p ξ ξ' q h
  have hi : (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _ i.hom =
      pushforwardStructureTransport ξ' ξ p q h.w := by
    change (Scheme.Modules.pullbackPushforwardAdjunction p).homEquiv _ _
      (pushforwardBaseChange p ξ ξ' q h.w (SheafOfModules.unit Z.ringCatSheaf) ≫
        (Scheme.Modules.pushforward ξ').map (pullbackUnitIso q).hom) = _
    have hh := pullbackUnitAdjunction _ _ q
    rw [Adjunction.homEquiv_unit] at hh
    rw [pushforwardBaseChange_comp_pushforward_map, hh, pushforwardBaseChangeOf_homEquiv]
    rfl
  let F := Scheme.Modules.pullback p
  have hw : F.map (structureToPushforward ξ) ≫ i.hom =
      (pullbackUnitIso p).hom ≫ structureToPushforward ξ' :=
    Picard.StructureKernelFlatBaseChange.structureMap_baseChange p ξ ξ' q h.w
  let E := PreservesCokernel.iso F (structureToPushforward ξ) ≪≫
    cokernel.mapIso _ (structureToPushforward ξ') (pullbackUnitIso p) i hw
  have hE : F.map (normalizationQuotientπ ξ) ≫ E.hom = i.hom ≫ normalizationQuotientπ ξ' := by
    simp only [E, normalizationQuotientπ, Iso.trans_hom, ← Category.assoc,
      PreservesCokernel.π_iso_hom, cokernel.mapIso_hom, cokernel.map, cokernel.π_desc]
  refine ⟨E, ?_⟩
  apply (cancel_epi (cokernel.π (structureToPushforward ξ))).mp
  let adj := Scheme.Modules.pullbackPushforwardAdjunction p
  refine (adj.homEquiv_naturality_left (normalizationQuotientπ ξ) E.hom).symm.trans ?_
  refine (congrArg (adj.homEquiv _ _) hE).trans ?_
  refine (adj.homEquiv_naturality_right i.hom (normalizationQuotientπ ξ')).trans ?_
  rw [show adj.homEquiv _ _ i.hom = _ from hi]
  exact (cokernel.π_desc _ _ _).symm

open Stacks.AlgebraicGeometry.FlatBaseChange

private def eval_equiv {S : Scheme.{u}} {F G : S.Modules} (i : F ≅ G) :
    Γ(F, ⊤) ≃ₗ[Γ(S, ⊤)] Γ(G, ⊤) where
  toFun := (i.hom.app ⊤).hom
  invFun := (i.inv.app ⊤).hom
  map_add' := map_add _
  map_smul' := Scheme.Modules.Hom.app_smul i.hom
  left_inv a := congrArg (fun f : F ⟶ F ↦ (f.app ⊤).hom a) i.hom_inv_id
  right_inv b := congrArg (fun f : G ⟶ G ↦ (f.app ⊤).hom b) i.inv_hom_id

private lemma sections_aux {A B : CommRingCat.{u}} {x : X ⟶ Spec A} {x' : X' ⟶ Spec B}
    {g : Spec B ⟶ Spec A} (hp : IsPullback p x' x g) [Flat g] [QuasiCompact x]
    [QuasiSeparated x] [IsFinite ξ] (hq : IsPullback q ξ' ξ p) :
    letI := baseAlgebra g
    ∃ E : Γ(Spec B, ⊤) ⊗[Γ(Spec A, ⊤)]
      Γ((Scheme.Modules.pushforward x).obj (normalizationQuotient ξ), ⊤) ≃ₗ[Γ(Spec B, ⊤)]
      Γ((Scheme.Modules.pushforward x').obj (normalizationQuotient ξ'), ⊤),
      ∀ m, E (1 ⊗ₜ[Γ(Spec A, ⊤)] m) =
        ((normalizationQuotientTransport ξ' ξ p q hq.w).app ⊤).hom m := by
  obtain ⟨i, hi⟩ := quotient_iso hq
  obtain ⟨e, he⟩ := exists_linearEquiv_sections_pushforward_pullback hp (normalizationQuotient ξ)
  let j := eval_equiv ((Scheme.Modules.pushforward x').mapIso i)
  refine ⟨e.trans j, fun m ↦ ?_⟩
  rw [LinearEquiv.trans_apply, he, one_smul, ← hi, Adjunction.homEquiv_unit]
  exact congrArg j (pullbackSectionsHom_top p (normalizationQuotient ξ) m)

variable {K K' : Type u} [Field K] [Field K'] [Algebra K K']

/-- Scalar extension carries a section to its image under the given square. -/
lemma sections {x : X ⟶ Spec (.of K)} {x' : X' ⟶ Spec (.of K')}
    (hp : IsPullback p x' x (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    [QuasiCompact x] [QuasiSeparated x] [IsFinite ξ] (hq : IsPullback q ξ' ξ p) :
    ∃ E : K' ⊗[K] NormalizationDefectSections x ξ ≃ₗ[K'] NormalizationDefectSections x' ξ',
      ∀ m, E (1 ⊗ₜ[K] m) = ((normalizationQuotientTransport ξ' ξ p q hq.w).app ⊤).hom m := by
  let φ := CommRingCat.ofHom (algebraMap K K')
  let R := Γ(Spec (.of K), ⊤)
  let S := Γ(Spec (.of K'), ⊤)
  let : Algebra K R := (Scheme.ΓSpecIso (.of K)).inv.hom.toAlgebra
  let : Algebra K' S := (Scheme.ΓSpecIso (.of K')).inv.hom.toAlgebra
  let : Algebra R S := baseAlgebra (Spec.map φ)
  let : Module R (NormalizationDefectSections x ξ) :=
    Module.compHom Γ(normalizationQuotient ξ, ⊤) x.appTop.hom
  let : Module S (NormalizationDefectSections x' ξ') :=
    Module.compHom Γ(normalizationQuotient ξ', ⊤) x'.appTop.hom
  obtain ⟨e, he⟩ := sections_aux hp hq
  have hk : ∀ a, algebraMap K' S (algebraMap K K' a) = algebraMap R S (algebraMap K R a) := by
    intro a
    exact (congrArg (fun f => f.hom a) (Scheme.ΓSpecIso_inv_naturality φ)).trans
      (appLE_top_apply (Spec.map φ) _).symm
  obtain ⟨E, hE⟩ := change_rings (M := NormalizationDefectSections x ξ)
    (N := NormalizationDefectSections x' ξ') (k := K) (l := K') (R := R) (S := S)
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K')).inv)
    hk (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) e
  exact ⟨E, fun m ↦ (hE m).trans (he m)⟩

section Composition
variable {X'' Z'' : Scheme.{u}} {ξ'' : Z'' ⟶ X''} {r : X'' ⟶ X'} {s : Z'' ⟶ Z'}
  (h : q ≫ ξ = ξ' ≫ p) (k : s ≫ ξ' = ξ'' ≫ r) (w : (s ≫ q) ≫ ξ = ξ'' ≫ (r ≫ p))

private lemma structure_comp :
    pushforwardStructureTransport ξ' ξ p q h ≫
      (Scheme.Modules.pushforward p).map (pushforwardStructureTransport ξ'' ξ' r s k) ≫
      (Scheme.Modules.pushforwardComp r p).hom.app _ =
      pushforwardStructureTransport ξ'' ξ (r ≫ p) (s ≫ q) w := by
  refine Scheme.Modules.hom_ext _ _ (fun U ↦ ?_)
  ext a
  have e₁ : ξ' ⁻¹ᵁ (p ⁻¹ᵁ U) = q ⁻¹ᵁ (ξ ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, ← h, Scheme.Hom.comp_preimage]
  have e₂ : ξ'' ⁻¹ᵁ (r ⁻¹ᵁ (p ⁻¹ᵁ U)) = s ⁻¹ᵁ (ξ' ⁻¹ᵁ (p ⁻¹ᵁ U)) := by
    rw [← Scheme.Hom.comp_preimage, ← k, Scheme.Hom.comp_preimage]
  have e₃ : ξ'' ⁻¹ᵁ ((r ≫ p) ⁻¹ᵁ U) = (s ≫ q) ⁻¹ᵁ (ξ ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage ξ'', ← w, Scheme.Hom.comp_preimage]
  suffices he : q.app (ξ ⁻¹ᵁ U) ≫ Z'.presheaf.map (eqToHom e₁).op ≫
        s.app (ξ' ⁻¹ᵁ (p ⁻¹ᵁ U)) ≫ Z''.presheaf.map (eqToHom e₂).op =
      (s ≫ q).app (ξ ⁻¹ᵁ U) ≫ Z''.presheaf.map (eqToHom e₃).op by
    exact congrArg (fun f => f.hom a) he
  rw [Scheme.Hom.naturality_assoc, Scheme.Hom.comp_app, Category.assoc, ← Functor.map_comp]
  rfl

@[reassoc]
private lemma π_transport {p : X' ⟶ X} {q : Z' ⟶ Z} (h : q ≫ ξ = ξ' ≫ p) :
    normalizationQuotientπ ξ ≫ normalizationQuotientTransport ξ' ξ p q h =
    pushforwardStructureTransport ξ' ξ p q h ≫
      (Scheme.Modules.pushforward p).map (normalizationQuotientπ ξ') :=
  cokernel.π_desc _ _ _

private lemma transport_comp :
    normalizationQuotientTransport ξ' ξ p q h ≫
      (Scheme.Modules.pushforward p).map (normalizationQuotientTransport ξ'' ξ' r s k) ≫
      (Scheme.Modules.pushforwardComp r p).hom.app _ =
      normalizationQuotientTransport ξ'' ξ (r ≫ p) (s ≫ q) w := by
  have : Epi (normalizationQuotientπ ξ) :=
    inferInstanceAs (Epi (cokernel.π (structureToPushforward ξ)))
  apply (cancel_epi (normalizationQuotientπ ξ)).mp
  rw [π_transport_assoc, π_transport, ← Functor.map_comp_assoc, π_transport,
    Functor.map_comp, Category.assoc, ← structure_comp h k w]
  simp only [Category.assoc, ← NatTrans.naturality, Functor.comp_map]

private def tr (h : q ≫ ξ = ξ' ≫ p) (m : Γ(normalizationQuotient ξ, ⊤)) :
    Γ(normalizationQuotient ξ', ⊤) :=
  ((normalizationQuotientTransport ξ' ξ p q h).app ⊤).hom m

private lemma tr_comp (m : Γ(normalizationQuotient ξ, ⊤)) : tr k (tr h m) = tr w m :=
  congrArg (fun f => (f.app ⊤).hom m) (transport_comp h k w)

private lemma tr_congr {p' : X' ⟶ X} {q' : Z' ⟶ Z} (h' : q' ≫ ξ = ξ' ≫ p')
    (hp : p = p') (hq : q = q') (m : Γ(normalizationQuotient ξ, ⊤)) :
    tr h m = tr h' m := by
  subst p' q'
  rfl

end Composition

/-- On the global quotient sections the scalar extension isomorphism intertwines
endomorphisms of both arrows related by the comparison square. -/
lemma sections_equivariant {x : X ⟶ Spec (.of K)} {x' : X' ⟶ Spec (.of K')}
    (hp : IsPullback p x' x (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    [QuasiCompact x] [QuasiSeparated x] [IsFinite ξ] (hq : IsPullback q ξ' ξ p) :
    ∃ E : K' ⊗[K] NormalizationDefectSections x ξ ≃ₗ[K'] NormalizationDefectSections x' ξ',
      ∀ {a : X ⟶ X} {b : Z ⟶ Z} {a' : X' ⟶ X'} {b' : Z' ⟶ Z'}
        (h : b ≫ ξ = ξ ≫ a) (ha : a ≫ x = x) (h' : b' ≫ ξ' = ξ' ≫ a') (ha' : a' ≫ x' = x'),
        a' ≫ p = p ≫ a → b' ≫ q = q ≫ b → ∀ m,
          E (1 ⊗ₜ[K] normalizationDefectMap a b h ha m) =
            normalizationDefectMap a' b' h' ha' (E (1 ⊗ₜ[K] m)) := by
  obtain ⟨E, he⟩ := sections hp hq
  refine ⟨E, ?_⟩
  intro a b a' b' h ha h' ha' u v m
  rw [he, he]
  change tr hq.w (tr h m) = tr h' (tr hq.w m)
  have w : (q ≫ b) ≫ ξ = ξ' ≫ (p ≫ a) := by rw [Category.assoc, h, ← Category.assoc, hq.w, Category.assoc]
  have w' : (b' ≫ q) ≫ ξ = ξ' ≫ (a' ≫ p) := by rw [u, v, w]
  exact (tr_comp h hq.w w m).trans ((tr_congr w w' u.symm v.symm m).trans
    (tr_comp hq.w h' w' m).symm)

end Langlands.AlgebraicGeometry.DefectExtension
