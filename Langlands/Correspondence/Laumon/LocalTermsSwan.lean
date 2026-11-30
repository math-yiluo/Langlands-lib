import Langlands.Correspondence.Laumon.EulerPoincare

noncomputable section

universe u uH uV uW

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Transport

variable {R : Type*} [CommRing R] {G : Type*} [Group G] {V W : Type*}
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {ρ : Representation R G V} {σ : Representation R G W}

/-- An intertwiner maps the vectors fixed by a subgroup to fixed vectors. -/
theorem map_fixedVectors_le (φ : ρ.IntertwiningMap σ) (S : Subgroup G) :
    (fixedVectors ρ S).map φ.toLinearMap ≤ fixedVectors σ S := by
  rintro _ ⟨v, hv, rfl⟩
  change ∀ k : S, σ (k : G) (φ v) = φ v
  intro k
  rw [← φ.isIntertwining]
  exact congrArg φ (hv k)

/-- An intertwiner maps the coinvariant kernel of a subgroup into the coinvariant kernel. -/
theorem map_coinvariantsKer_le (φ : ρ.IntertwiningMap σ) (S : Subgroup G) :
    (Representation.Coinvariants.ker (ρ.comp S.subtype)).map φ.toLinearMap ≤
      Representation.Coinvariants.ker (σ.comp S.subtype) := by
  rw [Representation.Coinvariants.ker, Submodule.map_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨⟨g, v⟩, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨(g, φ v), ?_⟩
  simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
    Representation.IntertwiningMap.toLinearMap_apply, map_sub, φ.isIntertwining]

/-- An equivalence of representations composed with its inverse is the identity. -/
theorem toLinearMap_comp_symm (e : ρ.Equiv σ) :
    e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id :=
  LinearMap.ext fun w ↦ e.apply_symm_apply w

/-- A representation equivalence carries the fixed vectors of a subgroup onto fixed vectors. -/
theorem map_fixedVectors_equiv (e : ρ.Equiv σ) (S : Subgroup G) :
    (fixedVectors ρ S).map e.toLinearMap = fixedVectors σ S := by
  refine le_antisymm (map_fixedVectors_le e.toIntertwiningMap S) ?_
  have h := Submodule.map_mono (f := e.toLinearMap) (map_fixedVectors_le e.symm.toIntertwiningMap S)
  rwa [← Submodule.map_comp, toLinearMap_comp_symm, Submodule.map_id] at h

/-- A representation equivalence carries the coinvariant kernel of a subgroup onto the
coinvariant kernel. -/
theorem map_coinvariantsKer_equiv (e : ρ.Equiv σ) (S : Subgroup G) :
    (Representation.Coinvariants.ker (ρ.comp S.subtype)).map e.toLinearMap =
      Representation.Coinvariants.ker (σ.comp S.subtype) := by
  refine le_antisymm (map_coinvariantsKer_le e.toIntertwiningMap S) ?_
  have h := Submodule.map_mono (f := e.toLinearMap)
    (map_coinvariantsKer_le e.symm.toIntertwiningMap S)
  rwa [← Submodule.map_comp, toLinearMap_comp_symm, Submodule.map_id] at h

end Transport

section Slopes

open ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]

/-- A representation equivalence carries each slope summand onto the slope summand. -/
theorem slopeSummand_map_equiv {A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H}
    {B : FiniteRepresentation.{0, uH, uW} (PadicAlgCl ℓ) H} (e : FiniteRepresentation.Equiv A B)
    (μ : ℝ) : (slopeSummand f A μ).map e.toLinearMap = slopeSummand f B μ := by
  unfold slopeSummand
  split_ifs
  · exact map_fixedVectors_equiv e _
  · rw [Submodule.map_inf _ e.toLinearEquiv.injective, map_fixedVectors_equiv e,
      map_coinvariantsKer_equiv e]
  · exact Submodule.map_bot _

/-- Laumon's Swan conductor `s(V)` is invariant under equivalence of representations. -/
theorem ladicSwan_eq_of_equiv {A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H}
    {B : FiniteRepresentation.{0, uH, uW} (PadicAlgCl ℓ) H} (e : FiniteRepresentation.Equiv A B) :
    ladicSwan f A = ladicSwan f B := by
  unfold ladicSwan
  congr 1
  funext μ
  rw [← slopeSummand_map_equiv f e μ]
  congr 2
  exact (LinearEquiv.finrank_map_eq e.toLinearEquiv _).symm

/-- The Swan conductor of a representation on the zero space is zero. -/
theorem ladicSwan_eq_zero_of_subsingleton (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H)
    [Subsingleton A] : ladicSwan f A = 0 := by
  unfold ladicSwan
  refine finsum_eq_zero_of_forall_eq_zero fun μ ↦ ?_
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

end Slopes

section Sheaf

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable {C : Scheme.{u}} [IsIntegral C] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The generic point of a nonempty open, followed by its inclusion, is the generic point of
`C`. -/
theorem curveGenericPoint_ι (U : C.Opens) [Nonempty U] :
    curveGenericPoint C U ≫ U.ι = C.fromSpecStalk (genericPoint C) :=
  Scheme.Opens.fromSpecStalkOfMem_ι _ _ _

/-- The punctured henselian neighbourhood at a place, followed by the inclusion of the open, does
not depend on the open. -/
theorem henselianPoint_ι (U : C.Opens) [Nonempty U] (W : C.Opens) [Nonempty W]
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) :
    henselianPoint C U W Q ≫ U.ι =
      Spec.map (CommRingCat.ofHom (algebraMap C.functionField (placeDecompositionField C W Q))) ≫
        C.fromSpecStalk (genericPoint C) := by
  rw [henselianPoint, Category.assoc, curveGenericPoint_ι]

/-- The Swan conductor computed with a completion datum does not depend on the open on which
the sheaf is restricted and lisse. -/
theorem completionSwan_eq_of_restrict (F : AdicSheaf ℓ C) (U U' : C.Opens) [Nonempty U]
    [Nonempty U'] (hU : IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj F))
    (hU' : IsAdicLisseSheaf ((U'.ι)^*ᵃ[ℓ].obj F)) {W : C.Opens} [Nonempty W]
    {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}
    (D : PlaceCompletionDatum C W Q) :
    completionSwan U ℓ ⟨_, hU⟩ D = completionSwan U' ℓ ⟨_, hU'⟩ D := by
  unfold completionSwan
  apply ladicSwan_eq_of_equiv
  apply FiniteRepresentation.equivOfIso
  exact (fieldMonodromyFunctor ℓ _ _).mapIso (ObjectProperty.isoMk _
    ((adicUpperStarCompIso ℓ ((henselianPoint_ι U W Q).trans
      (henselianPoint_ι U' W Q).symm)).app F))

/-- The Swan conductor of a lisse sheaf at a point does not depend on the open on which the sheaf
is restricted and lisse. -/
theorem lissePointSwan_eq_of_restrict (F : AdicSheaf ℓ C) (U U' : C.Opens) [Nonempty U]
    [Nonempty U'] (hU : IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj F))
    (hU' : IsAdicLisseSheaf ((U'.ι)^*ᵃ[ℓ].obj F)) (z : C) :
    lissePointSwan C ℓ U ⟨_, hU⟩ z = lissePointSwan C ℓ U' ⟨_, hU'⟩ z := by
  unfold lissePointSwan
  split_ifs
  · exact completionSwan_eq_of_restrict F U U' hU hU' _
  · rfl

/-- The Swan conductor of a sheaf at a point is the one computed on any nonempty open on which
the sheaf is lisse. -/
theorem sheafSwan_eq_lissePointSwan (F : AdicSheaf ℓ C) (U : C.Opens) [Nonempty U]
    (hU : IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj F)) (z : C) :
    sheafSwan C ℓ F z = lissePointSwan C ℓ U ⟨_, hU⟩ z := by
  unfold sheafSwan
  split_ifs with h
  · have : Nonempty h.choose := h.choose_spec.1
    exact lissePointSwan_eq_of_restrict F _ U _ hU z
  · exact absurd ⟨U, ‹_›, hU⟩ h

/-- The Swan conductor of the zero sheaf vanishes. -/
theorem sheafSwan_eq_zero_of_isZero {F : AdicSheaf ℓ C} (hF : IsZero F) (z : C) :
    sheafSwan C ℓ F z = 0 := by
  unfold sheafSwan
  split_ifs with h
  · have : Nonempty h.choose := h.choose_spec.1
    unfold lissePointSwan
    split_ifs with hc
    · unfold completionSwan boundaryMonodromy
      have h0 : IsZero ((WeilCoefficients.toModuleCat ℓ).obj ((stalkFunctor ℓ
          (fieldGeometricPoint (placeDecompositionField C hc.some.W hc.some.Q)
            (SeparableClosure C.functionField))).obj ((AdicSheaf.forget _).obj
          ((henselianPoint C h.choose hc.some.W hc.some.Q)^*ᵃ[ℓ].obj
            ((h.choose.ι)^*ᵃ[ℓ].obj F))))) := by
        apply Functor.map_isZero
        apply Functor.map_isZero
        apply Functor.map_isZero
        apply Functor.map_isZero
        exact Functor.map_isZero _ hF
      have : Subsingleton (fieldMonodromyRepresentation ℓ
          (placeDecompositionField C hc.some.W hc.some.Q) (SeparableClosure C.functionField)
          (ProEtale.LisseSheaf.upperStar ℓ (henselianPoint C h.choose hc.some.W hc.some.Q)
            ⟨_, h.choose_spec.2⟩)) :=
        ModuleCat.subsingleton_of_isZero h0
      exact ladicSwan_eq_zero_of_subsingleton _ _
    · rfl
  · rfl

end Sheaf

end Langlands.Henniart.Laumon
