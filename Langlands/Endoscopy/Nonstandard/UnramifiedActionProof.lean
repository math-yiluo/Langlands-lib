import Langlands.Endoscopy.Nonstandard.ModelInertia
import Langlands.Endoscopy.Nonstandard.BasedActionOrder
import Langlands.Endoscopy.Nonstandard.Out12Proof
import Langlands.Endoscopy.Nonstandard.TripleLeviProof
import Langlands.Endoscopy.Weighted.InvariantFrameExistence
import Langlands.GroupScheme.Reductive.StarActionContinuityProof

/-! # Hyperspecial models make the Galois action unramified -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel

namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization

open Langlands.GroupScheme Langlands.LocalGalois.Separable Langlands.Endoscopy.Weighted

section Transport

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- The Galois action on the root datum of a pinning, transported to the absolute
Galois group of `F` along an identification of the separable closure with `K`. -/
def transportedAction (A : DiagramPinned F K) (φ : SeparableClosure F ≃ₐ[F] K) :
    Gal(SeparableClosure F/F) →* A.datum.datum.Aut :=
  A.pin.galoisAction.comp (AlgEquiv.autCongr φ).toMonoidHom

theorem transportedAction_apply (A : DiagramPinned F K) (φ : SeparableClosure F ≃ₐ[F] K)
    (τ : Gal(SeparableClosure F/F)) :
    transportedAction A φ τ = A.pin.galoisAction ((φ.symm.trans τ).trans φ) := by
  change A.pin.galoisAction (AlgEquiv.autCongr φ τ) = _
  rw [AlgEquiv.autCongr_apply]
  rfl

/-- The transported Galois action is trivial on an open subgroup. -/
theorem isOpen_ker_transportedAction [Algebra.IsAlgebraic F K] (A : DiagramPinned F K)
    (φ : SeparableClosure F ≃ₐ[F] K) :
    IsOpen ((transportedAction A φ).ker : Set Gal(SeparableClosure F/F)) := by
  obtain ⟨L, hL, hfix⟩ := starActionContinuity F K A.group A.pin
  let L' : IntermediateField F (SeparableClosure F) := L.map φ.symm.toAlgHom
  have : FiniteDimensional F L' :=
    LinearEquiv.finiteDimensional (IntermediateField.equivMap L φ.symm.toAlgHom).toLinearEquiv
  refine Subgroup.isOpen_mono ?_ L'.fixingSubgroup_isOpen
  intro τ hτ
  rw [MonoidHom.mem_ker, transportedAction_apply]
  refine (hfix _ fun x hx => ?_).1
  have hx' : φ.symm x ∈ L' := ⟨x, hx, rfl⟩
  have hτx : τ (φ.symm x) = φ.symm x := (IntermediateField.mem_fixingSubgroup_iff L' τ).1 hτ _ hx'
  change φ (τ (φ.symm x)) = x
  rw [hτx, AlgEquiv.apply_symm_apply]

/-- The joint transported Galois action on two pinnings. -/
def jointAction (A B : DiagramPinned F K) (φ : SeparableClosure F ≃ₐ[F] K) :
    Gal(SeparableClosure F/F) →* A.datum.datum.Aut × B.datum.datum.Aut :=
  (transportedAction A φ).prod (transportedAction B φ)

/-- The image of the joint transported Galois action. -/
abbrev JointImage (A B : DiagramPinned F K) (φ : SeparableClosure F ≃ₐ[F] K) :=
  (jointAction A B φ).range

theorem isOpen_ker_jointAction [Algebra.IsAlgebraic F K] (A B : DiagramPinned F K)
    (φ : SeparableClosure F ≃ₐ[F] K) :
    IsOpen ((jointAction A B φ).ker : Set Gal(SeparableClosure F/F)) := by
  rw [jointAction, MonoidHom.ker_prod]
  exact (isOpen_ker_transportedAction A φ).inter (isOpen_ker_transportedAction B φ)

instance finite_jointImage [Algebra.IsAlgebraic F K] (A B : DiagramPinned F K)
    (φ : SeparableClosure F ≃ₐ[F] K) : Finite (JointImage A B φ) := by
  have := Subgroup.quotient_finite_of_isOpen _ (isOpen_ker_jointAction A B φ)
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (jointAction A B φ)).toEquiv

/-- The two pinnings of a Levi triple act together through the joint image. -/
def jointCommonAction [Algebra.IsAlgebraic F K] {A B : DiagramPinned F K} (T : LeviTriple A B)
    (φ : SeparableClosure F ≃ₐ[F] K) : CommonAction T.j (JointImage A B φ) where
  first := (MonoidHom.fst _ _).comp (JointImage A B φ).subtype
  second := (MonoidHom.snd _ _).comp (JointImage A B φ).subtype
  compat g := by
    obtain ⟨_, τ, rfl⟩ := g
    change T.j.ActsTogether (transportedAction A φ τ) (transportedAction B φ τ)
    rw [transportedAction_apply, transportedAction_apply]
    exact T.galois _

theorem jointCommonAction_first_apply [Algebra.IsAlgebraic F K] {A B : DiagramPinned F K}
    (T : LeviTriple A B) (φ : SeparableClosure F ≃ₐ[F] K) (τ : Gal(SeparableClosure F/F)) :
    (jointCommonAction T φ).first ((jointAction A B φ).rangeRestrict τ) =
      transportedAction A φ τ :=
  rfl

theorem jointCommonAction_second_apply [Algebra.IsAlgebraic F K] {A B : DiagramPinned F K}
    (T : LeviTriple A B) (φ : SeparableClosure F ≃ₐ[F] K) (τ : Gal(SeparableClosure F/F)) :
    (jointCommonAction T φ).second ((jointAction A B φ).rangeRestrict τ) =
      transportedAction B φ τ :=
  rfl

/-- The first projection of the joint image is injective. -/
theorem jointCommonAction_first_injective [Algebra.IsAlgebraic F K] {A B : DiagramPinned F K}
    (T : LeviTriple A B) (φ : SeparableClosure F ≃ₐ[F] K) :
    Function.Injective (jointCommonAction T φ).first := by
  intro g g' h
  have hg := (jointCommonAction T φ).compat g
  have hg' := (jointCommonAction T φ).compat g'
  have h2 := ((Isogeny.out12_faithful A.datum B.datum T.j _ _ hg).2 _ _ hg'
    (congrArg (fun a : A.datum.datum.Aut => a.weightEquiv.baseChange ℤ ℚ _ _) h.symm)).2
  exact Subtype.ext (Prod.ext h h2.symm)

/-- The full Levi pair: both Levi subsets are all roots, carried to each other by the
root and coroot scalings of the triple. -/
def fullLeviPair {A B : DiagramPinned F K} (T : LeviTriple A B) {Γ : Type*} [Group Γ]
    [Finite Γ] (ρ : CommonAction T.j Γ) : LeviPair ρ where
  first := Set.univ
  second := Set.univ
  levi₁ := isLevi_univ ρ.first
  levi₂ := isLevi_univ ρ.second
  roots := TripleLeviProof.carriesLines_of_scale T.j.pull
    (ratMap B.datum.X ∘ B.datum.datum.root) (ratMap A.datum.X ∘ A.datum.datum.root) T.τ T.b
    (fun i => (T.roots i).1.ne') (fun i => (T.roots i).2) Set.univ Set.univ
    (fun _ => ⟨fun _ => trivial, fun _ => trivial⟩)
  coroots := TripleLeviProof.carriesLines_of_scale T.j.push
    (ratMap A.datum.Y ∘ A.datum.datum.coroot) (ratMap B.datum.Y ∘ B.datum.datum.coroot)
    T.τ.symm (fun a => T.b (T.τ.symm a)) (fun a => (T.roots (T.τ.symm a)).1.ne')
    (fun a => by
      have h := T.coroots (T.τ.symm a)
      rw [Equiv.apply_symm_apply] at h
      exact h)
    Set.univ Set.univ (fun _ => ⟨fun _ => trivial, fun _ => trivial⟩)

end Transport

section Orbits

variable {D : BasedDatum}

/-- An orbit is fixed by a change of values as soon as one representative returns
to it, provided the lattice automorphism normalizes the Levi Weyl group. -/
theorem isFixedBy_toralOrbit_of {S : Set D.I} {L : Type*} [Field L]
    {a : D.X ≃ₗ[ℤ] D.X} (ha : ∀ w ∈ leviWeyl D S, a * w * a⁻¹ ∈ leviWeyl D S)
    {s : L →ₗ[ℤ] L} {Y : ToralPoint D L}
    (h : toralOrbit S (changePoint a s Y) = toralOrbit S Y) :
    (toralOrbit S Y).IsFixedBy a s := by
  intro Z hZ
  obtain ⟨w, hw, rfl⟩ := toralOrbit_eq_iff.1 hZ.symm
  rw [← h]
  refine (toralOrbit_eq_iff.2 ⟨a * w * a⁻¹, ha w hw, LinearMap.ext fun x => ?_⟩).symm
  have hx : (a * w * a⁻¹).symm x = a (w.symm (a.symm x)) := rfl
  change s (Y (a.symm ((a * w * a⁻¹).symm x))) = s (Y (w.symm (a.symm x)))
  rw [hx, LinearEquiv.symm_apply_apply]

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem pointTransport_weylPoint (φ : SeparableClosure F ≃ₐ[F] K) (w : D.X ≃ₗ[ℤ] D.X)
    (X : ToralPoint D K) :
    pointTransport φ (weylPoint w X) = weylPoint w (pointTransport φ X) :=
  rfl

theorem pointTransport_changePoint (φ : SeparableClosure F ≃ₐ[F] K) (a : D.X ≃ₗ[ℤ] D.X)
    (σ : Gal(SeparableClosure F/F)) (X : ToralPoint D K) :
    pointTransport φ (changePoint a
        ((φ.symm.trans σ).trans φ).toAddEquiv.toAddMonoidHom.toIntLinearMap X) =
      changePoint a (galoisValues σ) (pointTransport φ X) := by
  refine LinearMap.ext fun x => ?_
  change φ.symm (φ (σ (φ.symm (X (a.symm x))))) = σ (φ.symm (X (a.symm x)))
  rw [AlgEquiv.symm_apply_apply]

end Orbits

section Quotient

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]

/-- The joint image as an unramified quotient, once inertia acts trivially. -/
def jointQuotient [Algebra.IsAlgebraic F K] (A B : DiagramPinned F K)
    (φ : SeparableClosure F ≃ₐ[F] K) (h : separableInertia F ≤ (jointAction A B φ).ker) :
    UnramifiedQuotient F (JointImage A B φ) where
  proj := (jointAction A B φ).rangeRestrict
  surj := MonoidHom.rangeRestrict_surjective _
  open_ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact isOpen_ker_jointAction A B φ
  inertia := by
    rw [MonoidHom.ker_rangeRestrict]
    exact h

/-- Reductive integral models make inertia act trivially on both pinnings. -/
theorem separableInertia_le_ker_jointAction [CharZero F] [CharZero K] [IsAlgClosure F K]
    {A B : DiagramPinned F K} (hA : A.RationalChamber) (hB : B.RationalChamber)
    (M₁ : IntegralModel ↥𝒪[F] F A.group) (M₂ : IntegralModel ↥𝒪[F] F B.group)
    (h₁ : IsReductive M₁.group) (h₂ : IsReductive M₂.group) (φ : SeparableClosure F ≃ₐ[F] K) :
    separableInertia F ≤ (jointAction A B φ).ker := by
  intro τ hτ
  rw [jointAction, MonoidHom.ker_prod, Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker,
    transportedAction_apply, transportedAction_apply]
  exact ⟨modelInertia A hA M₁ h₁ φ τ hτ, modelInertia B hB M₂ h₂ φ τ hτ⟩

/-- The rational regular classes with nonempty stable class give regular parameters. -/
theorem exists_regularParameter [CharZero F] [CharZero K] [IsAlgClosure F K]
    {A B : DiagramPinned F K} (T : LeviTriple A B) (φ : SeparableClosure F ≃ₐ[F] K)
    (hinert : separableInertia F ≤ (jointAction A B φ).ker) (X : ToralPoint A.datum K)
    (hX : ToralRegular X) (hne : (stableToralClass A.pin X).Nonempty) :
    ∃ b : RegularParameter (jointQuotient A B φ hinert) (jointCommonAction T φ).first
      Set.univ, toralOrbit Set.univ (pointTransport φ X) = b.val := by
  have hfix := (stableToralClassRational A.pin X hX).1 hne
  refine ⟨⟨toralOrbit Set.univ (pointTransport φ X), ⟨pointTransport φ X, rfl, fun i => ?_⟩,
    fun σ => ?_⟩, rfl⟩
  · change φ.symm (X _) ≠ 0
    exact (map_ne_zero φ.symm).2 (hX i)
  · let g : JointImage A B φ := (jointAction A B φ).rangeRestrict σ
    refine isFixedBy_toralOrbit_of
      (fun w hw => leviWeyl_conj (isLevi_univ (jointCommonAction T φ).first) g hw) ?_
    have hg : (jointCommonAction T φ).first g = A.pin.galoisAction ((φ.symm.trans σ).trans φ) :=
      transportedAction_apply A φ σ
    rw [hg]
    have h1 := hfix ((φ.symm.trans σ).trans φ) X rfl
    rw [← T.chamber₁ ((φ.symm.trans σ).trans φ)] at h1
    obtain ⟨w, hw, hw'⟩ := toralOrbit_eq_iff.1 h1
    refine toralOrbit_eq_iff.2 ⟨w, hw, ?_⟩
    rw [← pointTransport_changePoint, ← pointTransport_weylPoint, hw']

end Quotient

/-- **Hyperspecial models make the Galois action unramified.** -/
theorem unramifiedAction : UnramifiedActionStatement := by
  intro n
  refine ⟨n.factorial, ?_⟩
  intro F K _ _ _ _ _ _ _ _ _ A B T hA _ hp _ M₁ M₂ h₁ h₂
  let φ : SeparableClosure F ≃ₐ[F] K := IsAlgClosure.equiv F (SeparableClosure F) K
  have : CharZero (SeparableClosure F) := φ.toAlgHom.toRingHom.charZero
  have hinert := separableInertia_le_ker_jointAction T.chamber₁ T.chamber₂ M₁ M₂ h₁ h₂ φ
  let ρ := jointCommonAction T.toLeviTriple φ
  let π := jointQuotient A B φ hinert
  let M : LeviPair ρ := fullLeviPair T.toLeviTriple ρ
  let ht := DiagramCartanProof.toralUnits T.j (SeparableClosure F)
  obtain ⟨j, hj, -⟩ := mapsRegularParameters_unique M π ht
  refine ⟨JointImage A B φ, inferInstance, inferInstance, ρ, M, π, φ, FrameSpace ρ.first,
    inferInstance, inferInstance, inferInstance, frameEquiv ρ.first, j, rfl, rfl, ?_,
    fun τ => transportedAction_apply A φ τ, fun τ => transportedAction_apply B φ τ,
    invariantFrame_frameEquiv ρ.first, fun _ => hj, ?_, ?_⟩
  · have hspan : A.datum.datum.corootSpan ℤ = ⊤ := by
      exact A.pin.corootSpan_eq_top_of_simplyConnected T.sc₁
    exact not_dvd_card_of_based hspan ρ.first (jointCommonAction_first_injective _ φ)
      (fun g => (ρ.compat g).1) hA hp
  · intro X hX hne
    exact exists_regularParameter T.toLeviTriple φ hinert X hX hne
  · intro b X hb
    have hpost := toralTransport_postcomp (DiagramCartanProof.toralUnits T.j K) ht
      φ.symm.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap X
    have hmap := hj b (pointTransport φ X) hb
    change toralOrbit Set.univ (φ.symm.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap.comp
      (toralTransport T.j K (DiagramCartanProof.toralUnits T.j K) X)) = _
    rw [← hpost]
    exact hmap

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization
