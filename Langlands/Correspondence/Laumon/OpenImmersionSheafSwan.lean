import Langlands.Correspondence.Laumon.OpenImmersionFunctionField
import Langlands.Correspondence.Laumon.CompletionSwanTransport
import Langlands.Correspondence.Laumon.FieldMonodromyBaseChange
import Langlands.Correspondence.Laumon.CompletionSwanIndependence
import Langlands.Correspondence.Laumon.PointCompletionChoiceExistence
import Langlands.Correspondence.Laumon.AffineLineEulerPoincareInputs
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseNilInvariance

/-!
# The Swan conductor along an open immersion

For an open immersion `j : Y → X` of integral schemes, a place of `K(Y)^sep` above a point `y`
of an affine open `W ⊆ Y`, with a completion datum, is carried by the isomorphisms of function
fields and separable closures along `j` to a place of `K(X)^sep` above `j y` in the affine open
`j(W)`, with a completion datum (`PointCompletionChoice.openImmersion`). The local monodromies
at the two places correspond, so the two completion data compute the same Swan conductor of an
`ℓ`-adic sheaf `F` on `X` and of its restriction `j^* F` (`completionSwan_openImmersion`).
Together with the independence of the completion choice (`completionSwanIndependence`) this
proves `OpenImmersionSheafSwanStatement`: the Swan conductor of a sheaf at a closed point of a
smooth curve over a finite field does not change under restriction to an open subscheme
containing the point (`openImmersionSheafSwan`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale Pointwise

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

open Langlands.Ramification.Local (semilinearAutCongr semilinearAutCongr_apply semilinearRestrict
  semilinearRestrict_algebraMap semilinearGaloisHomeomorph)

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section FieldTransport

variable (ℓ : ℕ) [Fact ℓ.Prime] {K L Ω ΩL : Type u} [Field K] [Field L] [Field Ω] [Field ΩL]
  [Algebra K Ω] [IsSepClosure K Ω] [Algebra L ΩL] [IsSepClosure L ΩL]
  (τ₀ : K ≃+* L) (τ : Ω ≃+* ΩL) (hτ : ∀ a, τ (algebraMap K Ω a) = algebraMap L ΩL (τ₀ a))

/-- **Field monodromy along an isomorphism of fields.** Let `τ₀ : K ≃ L` be an isomorphism of
fields and `τ : Ω ≃ Ω_L` an isomorphism of separable closures over it. The monodromy of the
pullback of a lisse sheaf `G` on `Spec K` along `Spec τ₀ : Spec L → Spec K` is the monodromy of
`G` restricted along the conjugation `g ↦ τ⁻¹ ∘ g ∘ τ : Gal(Ω_L/L) → Gal(Ω/K)`. -/
def fieldMonodromySemilinearEquiv (G : LisseSheaf ℓ (Spec (.of K))) :
    FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ L ΩL
        (G.upperStar ℓ (Spec.map (CommRingCat.ofHom τ₀.toRingHom))))
      (FiniteRepresentation.restrict (semilinearAutCongr τ₀ τ hτ).symm.toMonoidHom
        (fieldMonodromyRepresentation ℓ K Ω G)) := by
  letI : Algebra K L := τ₀.toRingHom.toAlgebra
  letI : Algebra K ΩL := ((algebraMap L ΩL).comp τ₀.toRingHom).toAlgebra
  haveI : IsScalarTower K L ΩL := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ι : Ω →ₐ[K] ΩL := { τ.toRingHom with commutes' := hτ }
  let e := fieldMonodromyBaseChange (L := L) ι G
  refine Representation.Equiv.mk e.symm fun g ↦ LinearMap.ext fun w ↦ ?_
  obtain ⟨v, rfl⟩ := e.surjective w
  have hc : ∀ x, ι ((semilinearAutCongr τ₀ τ hτ).symm g x) = g (ι x) := fun x => by
    change τ (τ.symm (g (τ x))) = g (τ x)
    exact τ.apply_symm_apply _
  have h : e (fieldMonodromy ℓ K Ω G ((semilinearAutCongr τ₀ τ hτ).symm g) v) =
      fieldMonodromy ℓ L ΩL (G.upperStar ℓ (Spec.map (CommRingCat.ofHom (algebraMap K L)))) g
        (e v) :=
    fieldMonodromyBaseChange_commutes (L := L) ι G _ g hc v
  change e.symm (fieldMonodromy ℓ L ΩL _ g (e v)) =
    fieldMonodromy ℓ K Ω G ((semilinearAutCongr τ₀ τ hτ).symm g) (e.symm (e v))
  simpa only [LinearEquiv.symm_apply_apply] using (congrArg e.symm h).symm

end FieldTransport

section IntegralClosure

variable {R S T V : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing V] [Algebra R S]
  [Algebra T V]

/-- An isomorphism `σ : S ≃ V` over an isomorphism `φ : R ≃ T` of base rings restricts to an
isomorphism of the integral closures of `R` in `S` and of `T` in `V`. -/
def integralClosureSemilinearEquiv (φ : R ≃+* T) (σ : S ≃+* V)
    (h : ∀ r, σ (algebraMap R S r) = algebraMap T V (φ r)) :
    integralClosure R S ≃+* integralClosure T V where
  toFun b := ⟨σ b, IsIntegral.map_of_comp_eq φ.toRingHom σ.toRingHom
    (RingHom.ext fun r => (h r).symm) b.2⟩
  invFun c := ⟨σ.symm c, IsIntegral.map_of_comp_eq φ.symm.toRingHom σ.symm.toRingHom
    (RingHom.ext fun t => by
      apply σ.injective
      change σ (algebraMap R S (φ.symm t)) = σ (σ.symm (algebraMap T V t))
      rw [h, φ.apply_symm_apply, σ.apply_symm_apply]) c.2⟩
  left_inv b := Subtype.ext (σ.symm_apply_apply _)
  right_inv c := Subtype.ext (σ.apply_symm_apply _)
  map_mul' b b' := Subtype.ext (map_mul σ _ _)
  map_add' b b' := Subtype.ext (map_add σ _ _)

/-- `integralClosureSemilinearEquiv` is `σ` on elements. -/
@[simp]
theorem coe_integralClosureSemilinearEquiv (φ : R ≃+* T) (σ : S ≃+* V)
    (h : ∀ r, σ (algebraMap R S r) = algebraMap T V (φ r)) (b : integralClosure R S) :
    (integralClosureSemilinearEquiv φ σ h b : V) = σ b :=
  rfl

end IntegralClosure

section Transport

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (j : Y ⟶ X) [IsOpenImmersion j]

/-- Conjugation by `openImmersionSepClosureEquiv`, an isomorphism of the absolute Galois groups
of the function fields along an open immersion. -/
abbrev openImmersionGaloisEquiv :
    Gal(SeparableClosure X.functionField/X.functionField) ≃*
      Gal(SeparableClosure Y.functionField/Y.functionField) :=
  semilinearAutCongr (openImmersionFunctionFieldEquiv j) (openImmersionSepClosureEquiv j)
    (openImmersionSepClosureEquiv_algebraMap j)

/-- `openImmersionGaloisEquiv j g` is `σ ∘ g ∘ σ⁻¹` for `σ = openImmersionSepClosureEquiv j`. -/
theorem openImmersionGaloisEquiv_apply (g : Gal(SeparableClosure X.functionField/X.functionField))
    (x : SeparableClosure Y.functionField) :
    openImmersionGaloisEquiv j g x =
      openImmersionSepClosureEquiv j (g ((openImmersionSepClosureEquiv j).symm x)) :=
  rfl

variable (W : Y.Opens) [Nonempty W]

/-- The isomorphism of separable closures along an open immersion `j` is compatible with the
isomorphism `Γ(X, j(W)) ≅ Γ(Y, W)`. -/
theorem openImmersionSepClosureEquiv_algebraMap_sections (r : Γ(X, j ''ᵁ W)) :
    openImmersionSepClosureEquiv j
        (algebraMap Γ(X, j ''ᵁ W) (SeparableClosure X.functionField) r) =
      algebraMap Γ(Y, W) (SeparableClosure Y.functionField) ((j.appIso W).hom r) := by
  rw [IsScalarTower.algebraMap_apply Γ(X, j ''ᵁ W) X.functionField,
    openImmersionSepClosureEquiv_algebraMap, ← algebraMap_appIso_hom,
    ← IsScalarTower.algebraMap_apply]

/-- The isomorphism of the integral closures of `Γ(X, j(W))` in `K(X)^sep` and of `Γ(Y, W)` in
`K(Y)^sep` given by `openImmersionSepClosureEquiv`. -/
def openImmersionIntegralClosureEquiv :
    integralClosure Γ(X, j ''ᵁ W) (SeparableClosure X.functionField) ≃+*
      integralClosure Γ(Y, W) (SeparableClosure Y.functionField) :=
  integralClosureSemilinearEquiv (j.appIso W).commRingCatIsoToRingEquiv
    (openImmersionSepClosureEquiv j) (openImmersionSepClosureEquiv_algebraMap_sections j W)

variable (Q : Ideal (integralClosure Γ(Y, W) (SeparableClosure Y.functionField)))

set_option synthInstance.maxHeartbeats 400000 in
/-- The place of `K(X)^sep` corresponding to a place `Q` of `K(Y)^sep` along an open immersion
`j`: the preimage of `Q` under `openImmersionIntegralClosureEquiv`. -/
def openImmersionPlace :
    Ideal (integralClosure Γ(X, j ''ᵁ W) (SeparableClosure X.functionField)) :=
  Q.comap (openImmersionIntegralClosureEquiv j W).toRingHom

set_option synthInstance.maxHeartbeats 400000 in
/-- Membership in the place along `j`. -/
theorem mem_openImmersionPlace_iff
    (b : integralClosure Γ(X, j ''ᵁ W) (SeparableClosure X.functionField)) :
    b ∈ openImmersionPlace j W Q ↔ openImmersionIntegralClosureEquiv j W b ∈ Q :=
  Iff.rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- The action of `g` on the place along `j` corresponds to the action of its conjugate. -/
theorem smul_openImmersionPlace (g : Gal(SeparableClosure X.functionField/X.functionField)) :
    g • openImmersionPlace j W Q =
      (openImmersionGaloisEquiv j g • Q).comap (openImmersionIntegralClosureEquiv j W).toRingHom := by
  ext b
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, mem_openImmersionPlace_iff,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have h : openImmersionIntegralClosureEquiv j W (g⁻¹ • b) =
      (openImmersionGaloisEquiv j g)⁻¹ • (openImmersionIntegralClosureEquiv j W).toRingHom b := by
    apply Subtype.ext
    change openImmersionSepClosureEquiv j (g.symm b) =
      (openImmersionGaloisEquiv j g).symm (openImmersionSepClosureEquiv j b)
    rw [AlgEquiv.eq_symm_apply, openImmersionGaloisEquiv_apply, RingEquiv.symm_apply_apply,
      AlgEquiv.apply_symm_apply]
  rw [h]

set_option synthInstance.maxHeartbeats 400000 in
/-- The stabilizers of the places along `j` correspond under conjugation. -/
theorem mem_stabilizer_openImmersionPlace_iff
    (g : Gal(SeparableClosure X.functionField/X.functionField)) :
    g ∈ MulAction.stabilizer Gal(SeparableClosure X.functionField/X.functionField)
        (openImmersionPlace j W Q) ↔
      openImmersionGaloisEquiv j g ∈
        MulAction.stabilizer Gal(SeparableClosure Y.functionField/Y.functionField) Q := by
  have key := smul_openImmersionPlace j W Q g
  constructor
  · intro h
    have h' : g • openImmersionPlace j W Q = openImmersionPlace j W Q := h
    rw [key] at h'
    exact Ideal.comap_injective_of_surjective _
      (openImmersionIntegralClosureEquiv j W).surjective h'
  · intro h
    have h' : openImmersionGaloisEquiv j g • Q = Q := h
    show g • openImmersionPlace j W Q = openImmersionPlace j W Q
    rw [key, h']
    rfl

set_option synthInstance.maxHeartbeats 400000 in
/-- `openImmersionSepClosureEquiv` carries the decomposition field of the place along `j` onto
the decomposition field of `Q`. -/
theorem openImmersionSepClosureEquiv_mem_placeDecompositionField_iff
    (x : SeparableClosure X.functionField) :
    openImmersionSepClosureEquiv j x ∈ placeDecompositionField Y W Q ↔
      x ∈ placeDecompositionField X (j ''ᵁ W) (openImmersionPlace j W Q) := by
  unfold placeDecompositionField
  rw [IntermediateField.mem_fixedField_iff, IntermediateField.mem_fixedField_iff]
  constructor
  · intro hx g hg
    have h := hx _ ((mem_stabilizer_openImmersionPlace_iff j W Q g).mp hg)
    rw [openImmersionGaloisEquiv_apply, RingEquiv.symm_apply_apply] at h
    exact (openImmersionSepClosureEquiv j).injective h
  · intro hx h hh
    obtain ⟨g, rfl⟩ := (openImmersionGaloisEquiv j).surjective h
    rw [openImmersionGaloisEquiv_apply, RingEquiv.symm_apply_apply,
      hx g ((mem_stabilizer_openImmersionPlace_iff j W Q g).mpr hh)]

set_option synthInstance.maxHeartbeats 400000 in
/-- The isomorphism of decomposition fields along `j`. -/
def openImmersionDecompositionFieldEquiv :
    placeDecompositionField X (j ''ᵁ W) (openImmersionPlace j W Q) ≃+*
      placeDecompositionField Y W Q :=
  semilinearRestrict (openImmersionSepClosureEquiv j)
    (openImmersionSepClosureEquiv_mem_placeDecompositionField_iff j W Q)

set_option synthInstance.maxHeartbeats 400000 in
/-- The isomorphism of decomposition fields along `j` extends `openImmersionFunctionFieldEquiv`. -/
theorem openImmersionDecompositionFieldEquiv_algebraMap (a : X.functionField) :
    openImmersionDecompositionFieldEquiv j W Q
        (algebraMap X.functionField
          (placeDecompositionField X (j ''ᵁ W) (openImmersionPlace j W Q)) a) =
      algebraMap Y.functionField (placeDecompositionField Y W Q)
        (openImmersionFunctionFieldEquiv j a) :=
  semilinearRestrict_algebraMap _ _ (openImmersionSepClosureEquiv_algebraMap j) _ a

set_option synthInstance.maxHeartbeats 400000 in
/-- Conjugation by `openImmersionSepClosureEquiv`, an isomorphism of the decomposition groups
along `j`. -/
abbrev openImmersionDecompositionMulEquiv :
    Gal(SeparableClosure X.functionField/placeDecompositionField X (j ''ᵁ W)
        (openImmersionPlace j W Q)) ≃*
      Gal(SeparableClosure Y.functionField/placeDecompositionField Y W Q) :=
  semilinearAutCongr (openImmersionDecompositionFieldEquiv j W Q) (openImmersionSepClosureEquiv j)
    (fun _ => rfl)

set_option synthInstance.maxHeartbeats 400000 in
/-- Conjugation by `openImmersionSepClosureEquiv`, as an isomorphism of topological groups of
the decomposition groups along `j`. -/
def openImmersionDecompositionGaloisEquiv :
    Gal(SeparableClosure X.functionField/placeDecompositionField X (j ''ᵁ W)
        (openImmersionPlace j W Q)) ≃ₜ*
      Gal(SeparableClosure Y.functionField/placeDecompositionField Y W Q) :=
  have hc : ∀ g x, openImmersionDecompositionMulEquiv j W Q g (openImmersionSepClosureEquiv j x) =
      openImmersionSepClosureEquiv j (g x) := fun g x => by
    change openImmersionSepClosureEquiv j (g ((openImmersionSepClosureEquiv j).symm
      (openImmersionSepClosureEquiv j x))) = _
    rw [RingEquiv.symm_apply_apply]
  { openImmersionDecompositionMulEquiv j W Q with
    continuous_toFun := (semilinearGaloisHomeomorph (openImmersionDecompositionFieldEquiv j W Q)
      (openImmersionSepClosureEquiv j) (fun _ => rfl) _ hc).continuous_toFun
    continuous_invFun := (semilinearGaloisHomeomorph (openImmersionDecompositionFieldEquiv j W Q)
      (openImmersionSepClosureEquiv j) (fun _ => rfl) _ hc).continuous_invFun }

set_option synthInstance.maxHeartbeats 400000 in
/-- **Transport of a completion datum along an open immersion.** A completion datum `D` at a
place `Q` of `K(Y)^sep` gives a completion datum at the place along `j`: the same Laurent series
field, the embeddings precomposed with the isomorphisms of decomposition fields and separable
closures along `j`, and the Galois isomorphism followed by conjugation. -/
def PlaceCompletionDatum.openImmersion (D : PlaceCompletionDatum Y W Q) :
    PlaceCompletionDatum X (j ''ᵁ W) (openImmersionPlace j W Q) where
  κ := D.κ
  ι₀ := D.ι₀.comp (openImmersionDecompositionFieldEquiv j W Q).toRingHom
  ι := D.ι.comp (openImmersionSepClosureEquiv j).toRingHom
  φ := D.φ.trans (openImmersionDecompositionGaloisEquiv j W Q).symm
  denseRange := by
    have h : Set.range (D.ι₀.comp (openImmersionDecompositionFieldEquiv j W Q).toRingHom) =
        Set.range D.ι₀ :=
      (openImmersionDecompositionFieldEquiv j W Q).surjective.range_comp _
    show Dense (Set.range _)
    rw [h]
    exact D.denseRange
  ι_eq a := D.ι_eq (openImmersionDecompositionFieldEquiv j W Q a)
  ι_φ g a := by
    change D.ι (openImmersionSepClosureEquiv j ((openImmersionSepClosureEquiv j).symm
      (D.φ g (openImmersionSepClosureEquiv j a)))) = g (D.ι (openImmersionSepClosureEquiv j a))
    rw [RingEquiv.apply_symm_apply]
    exact D.ι_φ g _
  integral b := D.integral (openImmersionIntegralClosureEquiv j W b)

set_option synthInstance.maxHeartbeats 400000 in
/-- **Transport of a completion choice along an open immersion.** A completion choice at `y`
on `Y` (an affine open `W ∋ y`, a place above `y` and a completion datum) gives a completion
choice at `j y` on `X`, with the affine open `j(W)`. -/
def PointCompletionChoice.openImmersion {y : Y} (c : PointCompletionChoice Y y) :
    PointCompletionChoice X (j y) where
  W := j ''ᵁ c.W
  isAffineOpen := c.isAffineOpen.image_of_isOpenImmersion j
  mem := ⟨y, c.mem, rfl⟩
  Q := openImmersionPlace j c.W c.Q
  isMaximal := by
    have := c.isMaximal
    exact Ideal.comap_isMaximal_of_surjective _ (openImmersionIntegralClosureEquiv j c.W).surjective
  comap_eq := by
    have h1 : (openImmersionIntegralClosureEquiv j c.W).toRingHom.comp
        (algebraMap Γ(X, j ''ᵁ c.W)
          (integralClosure Γ(X, j ''ᵁ c.W) (SeparableClosure X.functionField))) =
        (algebraMap Γ(Y, c.W) (integralClosure Γ(Y, c.W) (SeparableClosure Y.functionField))).comp
          (j.appIso c.W).hom.hom :=
      RingHom.ext fun r => Subtype.ext (openImmersionSepClosureEquiv_algebraMap_sections j c.W r)
    rw [openImmersionPlace, Ideal.comap_comap, h1, ← Ideal.comap_comap, c.comap_eq]
    have h2 := IsAffineOpen.comap_primeIdealOf_appLE (f := j) (x := y) (j ''ᵁ c.W)
      (c.isAffineOpen.image_of_isOpenImmersion j) c.W c.isAffineOpen
      (j.preimage_image_eq c.W).ge c.mem
    rw [← Scheme.Hom.appIso_hom'] at h2
    exact congrArg PrimeSpectrum.asIdeal h2
  datum := c.datum.openImmersion j

variable (ℓ : ℕ) [Fact ℓ.Prime]

set_option synthInstance.maxHeartbeats 400000 in
/-- The punctured henselian neighbourhoods at a place `Q` of `K(Y)^sep` and at the place along
`j` correspond under the isomorphism of decomposition fields. -/
theorem henselianPoint_openImmersion (U : X.Opens) [Nonempty U] (V : Y.Opens) [Nonempty V] :
    henselianPoint Y V W Q ≫ V.ι ≫ j =
      Spec.map (CommRingCat.ofHom (openImmersionDecompositionFieldEquiv j W Q).toRingHom) ≫
        henselianPoint X U (j ''ᵁ W) (openImmersionPlace j W Q) ≫ U.ι := by
  rw [← Category.assoc (henselianPoint Y V W Q), henselianPoint_ι, henselianPoint_ι,
    Category.assoc, ← SpecMap_openImmersionFunctionFieldHom_fromSpecStalk, ← Category.assoc,
    ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, openImmersionDecompositionFieldEquiv_algebraMap,
    ← openImmersionFunctionFieldEquiv_apply]

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Swan conductor along an open immersion.** For an `ℓ`-adic sheaf `F` on `X`, lisse on
a nonempty open `U`, with `j^* F` lisse on a nonempty open `V` of `Y`, a completion datum `D`
at a place of `K(Y)^sep` and its transport along `j` give the same Swan conductor. -/
theorem completionSwan_openImmersion (F : AdicSheaf ℓ X) (U : X.Opens) [Nonempty U]
    (hU : IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj F)) (V : Y.Opens) [Nonempty V]
    (hV : IsAdicLisseSheaf ((V.ι)^*ᵃ[ℓ].obj ((j)^*ᵃ[ℓ].obj F)))
    (D : PlaceCompletionDatum Y W Q) :
    completionSwan V ℓ ⟨_, hV⟩ D = completionSwan U ℓ ⟨_, hU⟩ (D.openImmersion j) := by
  let σQ := openImmersionDecompositionFieldEquiv j W Q
  let hY := henselianPoint Y V W Q
  let hX := henselianPoint X U (j ''ᵁ W) (openImmersionPlace j W Q)
  let s := Spec.map (CommRingCat.ofHom σQ.toRingHom)
  have hsq : hY ≫ V.ι ≫ j = s ≫ hX ≫ U.ι := henselianPoint_openImmersion j W Q U V
  let eF : (hY)^*ᵃ[ℓ].obj ((V.ι)^*ᵃ[ℓ].obj ((j)^*ᵃ[ℓ].obj F)) ≅
      (s)^*ᵃ[ℓ].obj ((hX)^*ᵃ[ℓ].obj ((U.ι)^*ᵃ[ℓ].obj F)) :=
    (hY)^*ᵃ[ℓ].mapIso ((adicUpperStarComp ℓ V.ι j).app F).symm ≪≫
      (adicUpperStarCompIso ℓ hsq).app F ≪≫
      (s)^*ᵃ[ℓ].mapIso ((adicUpperStarComp ℓ hX U.ι).app F)
  let e₁ : FiniteRepresentation.Equiv (boundaryMonodromy Y V ℓ W ⟨_, hV⟩ Q)
      (fieldMonodromyRepresentation ℓ (placeDecompositionField Y W Q)
        (SeparableClosure Y.functionField)
        ((LisseSheaf.upperStar ℓ hX ⟨_, hU⟩).upperStar ℓ s)) :=
    FiniteRepresentation.equivOfIso ((fieldMonodromyFunctor ℓ _ _).mapIso
      (ObjectProperty.isoMk _ eF))
  let e₂ := fieldMonodromySemilinearEquiv ℓ σQ (openImmersionSepClosureEquiv j) (fun _ => rfl)
    (LisseSheaf.upperStar ℓ hX ⟨_, hU⟩)
  have hφ : (D.openImmersion j).φ.symm.toMulEquiv.toMonoidHom.comp
      (openImmersionDecompositionMulEquiv j W Q).symm.toMonoidHom =
      D.φ.symm.toMulEquiv.toMonoidHom := by
    refine MonoidHom.ext fun g => ?_
    exact congrArg D.φ.symm ((openImmersionDecompositionMulEquiv j W Q).apply_symm_apply g)
  unfold completionSwan
  rw [ladicSwan_eq_of_equiv _ (e₁.trans e₂), ← hφ]
  exact ladicSwan_comp_mulEquiv _ (openImmersionDecompositionMulEquiv j W Q).symm _

end Transport

section Statement

/-- **The Swan conductor of a sheaf does not change under restriction to an open subscheme**
(`OpenImmersionSheafSwanStatement`; Laumon (2.2.1), p. 155). -/
theorem openImmersionSheafSwan : OpenImmersionSheafSwanStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _ _ Y _ j _ F y hy
  have hjy : j y ∈ X.left.finitePoints := by
    have : Finite (Y.residueField y) := Y.mem_finitePoints.1 hy
    exact X.left.mem_finitePoints.2
      (Finite.of_injective _ (j.residueFieldMap y).hom.injective)
  have : SmoothOfRelativeDimension 1 (j ≫ X.hom) := by
    have h : SmoothOfRelativeDimension (0 + 1) (j ≫ X.hom) := inferInstance
    rwa [zero_add] at h
  have : SmoothOfRelativeDimension 1 (Over.mk (j ≫ X.hom)).hom := ‹_›
  have : LocallyOfFiniteType (Over.mk (j ≫ X.hom)).hom :=
    (inferInstance : LocallyOfFiniteType (j ≫ X.hom))
  have : IsIntegral (Over.mk (j ≫ X.hom)).left := ‹IsIntegral Y›
  have hcY : Nonempty (PointCompletionChoice Y y) :=
    nonempty_pointCompletionChoice (Over.mk (j ≫ X.hom)) y hy
  by_cases hU : ∃ U : X.left.Opens, Nonempty U ∧ IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj F)
  · obtain ⟨U, hUne, hUl⟩ := hU
    have hVne : Nonempty (j ⁻¹ᵁ U) := by
      refine ⟨⟨genericPoint Y, ?_⟩⟩
      change j (genericPoint Y) ∈ U
      rw [genericPoint_eq_of_isOpenImmersion j]
      exact genericPoint_mem_open X.left U
    have hVl : IsAdicLisseSheaf (((j ⁻¹ᵁ U).ι)^*ᵃ[ℓ].obj ((j)^*ᵃ[ℓ].obj F)) :=
      IsAdicLisseSheaf.upperStar_upperStar_of_comp (morphismRestrict_ι j U).symm
        (IsAdicLisseSheaf.upperStar_of_comp rfl hUl)
    have hcX : Nonempty (PointCompletionChoice X.left (j y)) :=
      nonempty_pointCompletionChoice X (j y) hjy
    rw [sheafSwan_eq_lissePointSwan _ (j ⁻¹ᵁ U) hVl, sheafSwan_eq_lissePointSwan F U hUl]
    unfold lissePointSwan
    rw [dite_eq_left hcY, dite_eq_left hcX,
      completionSwan_openImmersion j _ _ ℓ F U hUl (j ⁻¹ᵁ U) hVl hcY.some.datum]
    exact completionSwanIndependence k ℓ X U ⟨_, hUl⟩ (j y) hjy (hcY.some.openImmersion j)
      hcX.some
  · have hrhs : sheafSwan X.left ℓ F (j y) = 0 := by
      unfold sheafSwan
      rw [dite_eq_right hU]
    rw [hrhs]
    unfold sheafSwan
    refine dite_eq_right ?_
    rintro ⟨V, hVne, hVl⟩
    apply hU
    refine ⟨j ''ᵁ V, inferInstance, ?_⟩
    have h1 : IsAdicLisseSheaf ((V.ι ≫ j)^*ᵃ[ℓ].obj F) :=
      hVl.of_iso ((adicUpperStarComp ℓ V.ι j).app F).symm
    have h2 : IsAdicLisseSheaf (((j.isoImage V).hom)^*ᵃ[ℓ].obj (((j ''ᵁ V).ι)^*ᵃ[ℓ].obj F)) :=
      IsAdicLisseSheaf.upperStar_upperStar_of_comp (j.isoImage_hom_ι V) h1
    exact IsAdicLisseSheaf.of_upperStar_of_isIso _ h2

end Statement

end Langlands.Henniart.Laumon
