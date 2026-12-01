import Langlands.MathlibBase
import Langlands.CategoryTheory.IsoAlgebraInvariants
import WeilConjectures.CategoryTheory.Abelian.RightDerived.Acyclic
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.IsoAlgebra
import Mathlib.CategoryTheory.Abelian.Refinements

/-! # Acyclicity for the invariants of an automorphism -/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor

namespace Langlands.IsoAlgebra

section Injective

variable {C : Type u} [Category.{v} C]

lemma aut_eq_str_hom (K : IsoAlgebra (𝟭 C)) : aut K = K.str.hom :=
  rfl

variable [Preadditive C] [HasBinaryBiproducts C]

/-- The automorphism `(x, y) ↦ (α x + y, y)` of `N ⊞ N`, for an algebra `(N, α)` of the identity
functor. -/
def extensionStr (K : IsoAlgebra (𝟭 C)) : K.carrier ⊞ K.carrier ≅ K.carrier ⊞ K.carrier where
  hom := biprod.desc (aut K ≫ biprod.inl) (biprod.inl + biprod.inr)
  inv := biprod.desc (K.str.inv ≫ biprod.inl) (biprod.inr - K.str.inv ≫ biprod.inl)
  hom_inv_id := by
    apply biprod.hom_ext'
    · simp [aut_eq_str_hom, -IsoAlgebra.str_hom]
    · simp
  inv_hom_id := by
    apply biprod.hom_ext'
    · simp [aut_eq_str_hom, -IsoAlgebra.str_hom]
    · simp [aut_eq_str_hom, -IsoAlgebra.str_hom]

/-- The algebra `(N ⊞ N, extensionStr K)`, an extension of `(N, 𝟙)` by `(N, α)`. -/
def extension (K : IsoAlgebra (𝟭 C)) : IsoAlgebra (𝟭 C) :=
  Endofunctor.IsoAlgebra.mk (K.carrier ⊞ K.carrier) (extensionStr K)

/-- The inclusion of `(N, α)` into `extension K` as the first summand. -/
def toExtension (K : IsoAlgebra (𝟭 C)) : K ⟶ extension K :=
  ObjectProperty.homMk ⟨biprod.inl, biprod.inl_desc _ _⟩

/-- The computation behind `exists_comp_aut_sub_id_eq_id`: a retraction `g` of the first
inclusion `N ⟶ N ⊞ N` which intertwines `extensionStr` and `α` gives the right inverse
`biprod.inr ≫ g` of `α - 𝟙`. -/
lemma comp_aut_sub_id_eq_id_of_retraction {N : C} (α : N ⟶ N) (g : N ⊞ N ⟶ N)
    (hr : biprod.inl ≫ g = 𝟙 N)
    (hcomm : g ≫ α = biprod.desc (α ≫ biprod.inl) (biprod.inl + biprod.inr) ≫ g) :
    (biprod.inr ≫ g) ≫ (α - 𝟙 N) = 𝟙 N := by
  rw [Preadditive.comp_sub, Category.comp_id, Category.assoc, hcomm, ← Category.assoc,
    biprod.inr_desc, Preadditive.add_comp, hr, add_sub_cancel_right]

/-- For an injective algebra `(N, α)` of the identity functor, `α - 𝟙` has a right inverse. -/
theorem exists_comp_aut_sub_id_eq_id (K : IsoAlgebra (𝟭 C)) [Injective K] :
    ∃ s : K.carrier ⟶ K.carrier, s ≫ (aut K - 𝟙 K.carrier) = 𝟙 K.carrier := by
  have : Mono (toExtension K) := (Endofunctor.IsoAlgebra.forget (𝟭 C)).mono_of_mono_map
    (show Mono (biprod.inl : K.carrier ⟶ K.carrier ⊞ K.carrier) from inferInstance)
  let r : extension K ⟶ K := Injective.factorThru (𝟙 K) (toExtension K)
  have hr : (biprod.inl : K.carrier ⟶ _) ≫ r.hom.f = 𝟙 K.carrier :=
    congrArg (fun φ ↦ φ.hom.f) (Injective.comp_factorThru (𝟙 K) (toExtension K))
  exact ⟨_, comp_aut_sub_id_eq_id_of_retraction (aut K) r.hom.f hr (comm_aut r)⟩

/-- For an injective algebra `(N, α)` of the identity functor, `α - 𝟙` is an epimorphism. -/
instance epi_aut_sub_id_of_injective (K : IsoAlgebra (𝟭 C)) [Injective K] :
    Epi (aut K - 𝟙 K.carrier) := by
  obtain ⟨s, hs⟩ := exists_comp_aut_sub_id_eq_id K
  have := IsSplitEpi.mk' ⟨s, hs⟩
  infer_instance

end Injective

section Acyclic

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The inclusion of the invariants of `(N, α)` into `N`. -/
def invariantsι (K : IsoAlgebra (𝟭 C)) : (invariants C).obj K ⟶ K.carrier :=
  equalizer.ι (aut K) (𝟙 K.carrier)

instance (K : IsoAlgebra (𝟭 C)) : Mono (invariantsι K) :=
  inferInstanceAs (Mono (equalizer.ι (aut K) (𝟙 K.carrier)))

@[reassoc (attr := simp)]
lemma invariantsι_aut (K : IsoAlgebra (𝟭 C)) : invariantsι K ≫ aut K = invariantsι K :=
  (equalizer.condition (aut K) (𝟙 K.carrier)).trans (Category.comp_id _)

@[reassoc (attr := simp)]
lemma invariantsι_aut_sub_id (K : IsoAlgebra (𝟭 C)) :
    invariantsι K ≫ (aut K - 𝟙 K.carrier) = 0 := by
  rw [Preadditive.comp_sub, invariantsι_aut, Category.comp_id, sub_self]

@[reassoc (attr := simp)]
lemma invariants_map_invariantsι {K K' : IsoAlgebra (𝟭 C)} (φ : K ⟶ K') :
    (invariants C).map φ ≫ invariantsι K' = invariantsι K ≫ φ.hom.f :=
  invariants_map_ι φ

/-- A morphism into `N` on which `α` acts trivially factors through the invariants. -/
def invariantsLift {A : C} {K : IsoAlgebra (𝟭 C)} (x : A ⟶ K.carrier) (h : x ≫ aut K = x) :
    A ⟶ (invariants C).obj K :=
  equalizer.lift x (h.trans (Category.comp_id x).symm)

@[reassoc (attr := simp)]
lemma invariantsLift_invariantsι {A : C} {K : IsoAlgebra (𝟭 C)} (x : A ⟶ K.carrier)
    (h : x ≫ aut K = x) : invariantsLift x h ≫ invariantsι K = x :=
  equalizer.lift_ι _ _

/-- Morphisms of algebras of the identity functor commute with `aut - 𝟙`. -/
@[reassoc]
lemma comm_aut_sub_id {K K' : IsoAlgebra (𝟭 C)} (φ : K ⟶ K') :
    φ.hom.f ≫ (aut K' - 𝟙 K'.carrier) = (aut K - 𝟙 K.carrier) ≫ φ.hom.f := by
  rw [Preadditive.comp_sub, Preadditive.sub_comp, comm_aut, Category.comp_id, Category.id_comp]

/-- A short complex of algebras of the identity functor is short exact as soon as its
underlying short complex is. -/
lemma shortExact_of_shortExact_map_forget {S : ShortComplex (IsoAlgebra (𝟭 C))}
    (h : (S.map (Endofunctor.IsoAlgebra.forget (𝟭 C))).ShortExact) : S.ShortExact :=
  ShortComplex.ShortExact.mk'
    ((S.exact_map_iff_of_faithful (Endofunctor.IsoAlgebra.forget (𝟭 C))).1 h.exact)
    ((Endofunctor.IsoAlgebra.forget (𝟭 C)).mono_of_mono_map h.mono_f)
    ((Endofunctor.IsoAlgebra.forget (𝟭 C)).epi_of_epi_map h.epi_g)

/-- The underlying short complex of a short exact sequence of algebras of the identity
functor, written with the underlying morphisms. -/
lemma shortExact_underlying {S : ShortComplex (IsoAlgebra (𝟭 C))} (hS : S.ShortExact) :
    (ShortComplex.mk S.f.hom.f S.g.hom.f
      (S.map (Endofunctor.IsoAlgebra.forget (𝟭 C))).zero).ShortExact :=
  hS.map_of_exact (Endofunctor.IsoAlgebra.forget (𝟭 C))

/-- In a short exact sequence `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` of algebras of the identity functor,
if `aut K₂ - 𝟙` is an epimorphism, then so is `aut K₃ - 𝟙`. -/
lemma epi_aut_sub_id_X₃ {S : ShortComplex (IsoAlgebra (𝟭 C))} (hS : S.ShortExact)
    [Epi (aut S.X₂ - 𝟙 S.X₂.carrier)] : Epi (aut S.X₃ - 𝟙 S.X₃.carrier) := by
  have : Epi S.g.hom.f := (shortExact_underlying hS).epi_g
  have : Epi (S.g.hom.f ≫ (aut S.X₃ - 𝟙 S.X₃.carrier)) := by
    rw [comm_aut_sub_id]
    exact epi_comp _ _
  exact epi_of_epi S.g.hom.f _

/-- In a short exact sequence `0 ⟶ K₁ ⟶ K₂ ⟶ K₃ ⟶ 0` of algebras of the identity functor,
if `aut K₁ - 𝟙` is an epimorphism, then the invariants of `K₂` map onto the invariants of
`K₃`. This is the part `inv K₂ ⟶ inv K₃ ⟶ coker (aut K₁ - 𝟙)` of the snake lemma for the
endomorphism `aut - 𝟙` of the sequence; the proof is a diagram chase with refinements. -/
theorem epi_invariants_map_g {S : ShortComplex (IsoAlgebra (𝟭 C))} (hS : S.ShortExact)
    [Epi (aut S.X₁ - 𝟙 S.X₁.carrier)] : Epi ((invariants C).map S.g) := by
  have hS' := shortExact_underlying hS
  have hg : Epi S.g.hom.f := hS'.epi_g
  have hfg : S.f.hom.f ≫ S.g.hom.f = 0 := (S.map (Endofunctor.IsoAlgebra.forget (𝟭 C))).zero
  rw [epi_iff_surjective_up_to_refinements]
  intro A y
  obtain ⟨A₁, π₁, hπ₁, x, hx⟩ :=
    surjective_up_to_refinements_of_epi S.g.hom.f (y ≫ invariantsι S.X₃)
  have hx₀ : (x ≫ (aut S.X₂ - 𝟙 S.X₂.carrier)) ≫ S.g.hom.f = 0 := by
    rw [Category.assoc, ← comm_aut_sub_id, ← Category.assoc, ← hx]
    simp only [Category.assoc, invariantsι_aut_sub_id, Limits.comp_zero]
  obtain ⟨A₂, π₂, hπ₂, z, hz⟩ := hS'.exact.exact_up_to_refinements _ hx₀
  change A₂ ⟶ S.X₁.carrier at z
  change π₂ ≫ x ≫ (aut S.X₂ - 𝟙 S.X₂.carrier) = z ≫ S.f.hom.f at hz
  obtain ⟨A₃, π₃, hπ₃, w, hw⟩ :=
    surjective_up_to_refinements_of_epi (aut S.X₁ - 𝟙 S.X₁.carrier) z
  let x' : A₃ ⟶ S.X₂.carrier := π₃ ≫ π₂ ≫ x - w ≫ S.f.hom.f
  have hx' : x' ≫ aut S.X₂ = x' := by
    rw [← sub_eq_zero]
    have h₁ : (π₃ ≫ π₂ ≫ x) ≫ (aut S.X₂ - 𝟙 S.X₂.carrier) = (π₃ ≫ z) ≫ S.f.hom.f := by
      rw [Category.assoc, Category.assoc, hz, Category.assoc]
    have h₂ : (w ≫ S.f.hom.f) ≫ (aut S.X₂ - 𝟙 S.X₂.carrier) = (π₃ ≫ z) ≫ S.f.hom.f := by
      rw [Category.assoc, comm_aut_sub_id, ← Category.assoc, hw]
    calc x' ≫ aut S.X₂ - x' = x' ≫ (aut S.X₂ - 𝟙 S.X₂.carrier) := by
          rw [Preadditive.comp_sub, Category.comp_id]
      _ = 0 := by rw [Preadditive.sub_comp, h₁, h₂, sub_self]
  refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, inferInstance, invariantsLift x' hx', ?_⟩
  rw [← cancel_mono (invariantsι S.X₃)]
  simp only [Category.assoc, invariants_map_invariantsι, invariantsLift_invariantsι_assoc, x',
    Preadditive.sub_comp, hfg, Limits.comp_zero, sub_zero, hx]

variable [HasInjectiveResolutions (IsoAlgebra (𝟭 C))]

/-- The invariants are left exact, being a right adjoint. -/
instance : PreservesFiniteLimits (invariants C) := by
  have := (trivialInvariantsAdjunction C).rightAdjoint_preservesLimits
  infer_instance

/-- **Acyclicity of invariants.** An algebra `(N, α)` of the identity functor with `α - 𝟙`
an epimorphism is acyclic for the invariants: `R^q (invariants) (N, α) = 0` for `q > 0`. -/
theorem invariants_rightAcyclic_of_epi (K : IsoAlgebra (𝟭 C)) [Epi (aut K - 𝟙 K.carrier)] :
    (invariants C).rightAcyclic K :=
  Functor.rightAcyclic_of_epi_map_g (invariants C) (fun K ↦ Epi (aut K - 𝟙 K.carrier))
    (fun _ _ ↦ inferInstance)
    (fun S hS _ (_ : Epi (aut S.X₂ - 𝟙 S.X₂.carrier)) ↦ epi_aut_sub_id_X₃ hS)
    (fun S hS (_ : Epi (aut S.X₁ - 𝟙 S.X₁.carrier)) ↦ epi_invariants_map_g hS) ‹_›

end Acyclic

section FixedStructure

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {L : C ⥤ D} {T : D ⥤ D} (e : L ⋙ T ≅ L) {R : D ⥤ C} (adj : L ⊣ R) [T.IsEquivalence]
  [T.Additive] [R.Additive]

/-- The automorphism of `R M` obtained from an algebra `K = (M, φ : T M ≅ M)` of `T` by
transport along `R`: the structure automorphism of
`mapOfNatIso (mateIso adj (exchangeIso e))` applied to `K`. The functor
`ofCompIsoRightAdjoint e adj` sends `K` to its invariants. -/
def transportAut (K : IsoAlgebra T) : R.obj K.carrier ⟶ R.obj K.carrier :=
  aut ((IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (exchangeIso e))).obj K)

/-- The condition that `transportAut e adj K - 𝟙` is an epimorphism. -/
def TransportAutSubIdEpi (K : IsoAlgebra T) : Prop :=
  Epi (transportAut e adj K - 𝟙 _)

/-- The transport `mapOfNatIso (exchangeIso e)` of algebras along `L` preserves
monomorphisms if `L` does. -/
lemma preservesMonomorphisms_mapOfNatIso_exchangeIso [L.PreservesMonomorphisms] :
    (IsoAlgebra.mapOfNatIso (exchangeIso e)).PreservesMonomorphisms where
  preserves f _ := by
    have : Mono f.hom.f := (Endofunctor.IsoAlgebra.forget (𝟭 C)).map_mono f
    exact (Endofunctor.IsoAlgebra.forget T).mono_of_mono_map
      (show Mono (L.map f.hom.f) from inferInstance)

omit [R.Additive] in
/-- The transport `mapOfNatIso (mateIso adj (exchangeIso e))` of algebras along `R` sends
injective objects to injective objects, being right adjoint to a functor preserving
monomorphisms. -/
lemma injective_mapOfNatIso_mateIso_obj [L.PreservesMonomorphisms] (I : IsoAlgebra T)
    [Injective I] :
    Injective ((IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (exchangeIso e))).obj I) := by
  have := preservesMonomorphisms_mapOfNatIso_exchangeIso e
  exact Injective.injective_of_adjoint (IsoAlgebra.mapOfNatIsoAdjunction adj (exchangeIso e)
    (IsoAlgebra.mateIso adj (exchangeIso e))
    (IsoAlgebra.mateEquiv_natTrans_eq_mateIso_hom adj (exchangeIso e))) I

omit [T.Additive] [R.Additive] in
/-- The underlying object of an injective algebra of the autoequivalence `T` is injective, if
coproducts indexed by `ℤ` exist and are exact in `D`. -/
lemma injective_carrier_of_injective [HasColimitsOfShape (Discrete ℤ) D]
    [HasExactColimitsOfShape (Discrete ℤ) D] (I : IsoAlgebra T) [Injective I] :
    Injective I.carrier :=
  Injective.injective_of_adjoint (Endofunctor.IsoAlgebra.Free.adjunction T) I

/-- **Acyclicity for the right adjoint of `ofCompIso e`.** Let `K = (M, φ)` be an algebra of the
autoequivalence `T` such that `M` is `R`-acyclic and `transportAut e adj K - 𝟙` is an
epimorphism. Then `K` is acyclic for `ofCompIsoRightAdjoint e adj`, the invariants of
`transportAut e adj K`. -/
theorem ofCompIsoRightAdjoint_rightAcyclic [HasInjectiveResolutions (IsoAlgebra T)]
    [HasInjectiveResolutions D] [L.PreservesMonomorphisms] [HasColimitsOfShape (Discrete ℤ) D]
    [HasExactColimitsOfShape (Discrete ℤ) D] {K : IsoAlgebra T} (hK : R.rightAcyclic K.carrier)
    (hK' : TransportAutSubIdEpi e adj K) :
    (ofCompIsoRightAdjoint e adj).rightAcyclic K := by
  have hK' : Epi (aut ((IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (exchangeIso e))).obj K) -
      𝟙 _) := hK'
  have := (ofCompIsoAdjunction e adj).rightAdjoint_preservesLimits
  have := adj.rightAdjoint_preservesLimits
  let P := IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (exchangeIso e))
  have hP : ∀ S : ShortComplex (IsoAlgebra T), S.ShortExact → R.rightAcyclic S.X₁.carrier →
      (S.map P).ShortExact := fun S hS h₁ ↦
    shortExact_of_shortExact_map_forget
      ((hS.map_of_exact (Endofunctor.IsoAlgebra.forget T)).map_of_rightAcyclic h₁)
  refine Functor.rightAcyclic_of_epi_map_g (ofCompIsoRightAdjoint e adj)
    (fun K ↦ R.rightAcyclic K.carrier ∧ Epi (aut (P.obj K) - 𝟙 (P.obj K).carrier))
    (fun I _ ↦ ?_) (fun S hS h₁ h₂ ↦ ?_) (fun S hS h₁ ↦ ?_) ⟨hK, hK'⟩
  · have := injective_carrier_of_injective I
    have := injective_mapOfNatIso_mateIso_obj e adj I
    exact ⟨Functor.rightAcyclic_of_injective _, inferInstance⟩
  · have : Epi (aut (S.map P).X₂ - 𝟙 (S.map P).X₂.carrier) := h₂.2
    exact ⟨(hS.map_of_exact (Endofunctor.IsoAlgebra.forget T)).rightAcyclic_X₃ h₁.1 h₂.1,
      epi_aut_sub_id_X₃ (hP S hS h₁.1)⟩
  · have : Epi (aut (S.map P).X₁ - 𝟙 (S.map P).X₁.carrier) := h₁.2
    exact epi_invariants_map_g (hP S hS h₁.1)

end FixedStructure

end Langlands.IsoAlgebra
