import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import Langlands.CommutativeAlgebra.DifferenceIdealUniformizer

/-!
# Fixed points of an endomorphism of a curve and their multiplicities

Local geometry of the fixed locus of an endomorphism `s` of a scheme, in terms of
`fixedPointStalkMap` and `fixedPointMultiplicity` of `Langlands.Correspondence.Laumon.EulerPoincare`:
the points of any equalizer of `𝟙` and `s`, the kernels of its stalk maps (the difference ideals),
the lengths of its local rings (the fixed-point multiplicities), and, for a nonidentity
endomorphism of a proper smooth integral curve over a field, the finiteness of the multiplicities
and of the set of fixed points of nonzero multiplicity. Over an algebraically closed field, the
multiplicity at a closed fixed point is the length of `𝒪_{X,x} / (s^♯ t - t)` for a generator `t`
of the maximal ideal.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

namespace Langlands.Henniart.Laumon

section Scheme

variable {X : Scheme.{u}}

lemma isLocalHom_stalkSpecializes_of_eq {y z : X} (h : y = z) :
    IsLocalHom (X.presheaf.stalkSpecializes (specializes_of_eq h)).hom := by
  subst h
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact isLocalHom_id _

instance isLocalHom_fixedPointStalkMap (s : X ⟶ X) {x : X} (hx : s x = x) :
    IsLocalHom (fixedPointStalkMap s hx).hom := by
  have := isLocalHom_stalkSpecializes_of_eq hx
  rw [fixedPointStalkMap, CommRingCat.hom_comp]
  infer_instance

/-- The local ring map `σ^♯` at a fixed point `x` is the stalk-level description of `σ` near `x`:
`Spec 𝒪_{X,x} → X → X` equals `Spec σ^♯` followed by `Spec 𝒪_{X,x} → X`. -/
theorem fromSpecStalk_comp_eq (s : X ⟶ X) {x : X} (hx : s x = x) :
    X.fromSpecStalk x ≫ s = Spec.map (fixedPointStalkMap s hx) ≫ X.fromSpecStalk x := by
  rw [fixedPointStalkMap, Spec.map_comp, Category.assoc,
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- A morphism `Spec R → X` from a local ring through `Spec 𝒪_{X,x}` determines the local ring map
`𝒪_{X,x} → R`. -/
lemma specMap_comp_fromSpecStalk_injective {R : CommRingCat.{u}} [IsLocalRing R] {x : X}
    {ψ₁ ψ₂ : X.presheaf.stalk x ⟶ R} [IsLocalHom ψ₁.hom] [IsLocalHom ψ₂.hom]
    (h : Spec.map ψ₁ ≫ X.fromSpecStalk x = Spec.map ψ₂ ≫ X.fromSpecStalk x) : ψ₁ = ψ₂ := by
  have := (SpecToEquivOfLocalRing X R).symm.injective (a₁ := ⟨x, ψ₁, ‹_›⟩)
    (a₂ := ⟨x, ψ₂, ‹_›⟩) h
  obtain ⟨h₁, e⟩ := SpecToEquivOfLocalRing_eq_iff.mp this
  simpa using e

lemma map_eq_zero_of_mem_maximalIdeal {R : Type*} [CommRing R] [IsLocalRing R] {K : Type*}
    [Field K] (ψ : R →+* K) [IsLocalHom ψ] {a : R} (ha : a ∈ maximalIdeal R) : ψ a = 0 := by
  by_contra h
  exact ha (isUnit_of_map_unit ψ a (Ne.isUnit h))

lemma mem_maximalIdeal_of_map_eq_zero {R : Type*} [CommRing R] [IsLocalRing R] {K : Type*}
    [Field K] (ψ : R →+* K) {a : R} (ha : ψ a = 0) : a ∈ maximalIdeal R := by
  intro hu
  have := hu.map ψ
  rw [ha] at this
  exact not_isUnit_zero this

/-- **Fixed field-valued points.** A point `g : Spec K → X` with values in a field, centred at
`x`, is fixed by `s` (that is, `g ≫ s = g`) if and only if `s(x) = x` and `s^♯` acts trivially
modulo the maximal ideal of `𝒪_{X,x}`, i.e. `s^♯ a - a ∈ 𝔪_x` for every `a`. -/
theorem comp_eq_self_iff {K : Type u} [Field K] (s : X ⟶ X) (g : Spec (.of K) ⟶ X) (x : X)
    (hgx : g (closedPoint (CommRingCat.of K)) = x) :
    g ≫ s = g ↔ ∃ hx : s x = x,
      ∀ a, (fixedPointStalkMap s hx).hom a - a ∈ maximalIdeal (X.presheaf.stalk x) := by
  subst hgx
  set ψ := Scheme.stalkClosedPointTo g
  have hg : Spec.map ψ ≫ X.fromSpecStalk _ = g := Scheme.Spec_stalkClosedPointTo_fromSpecStalk g
  constructor
  · intro h
    have hy : s (g (closedPoint (CommRingCat.of K))) = g (closedPoint (CommRingCat.of K)) := by
      exact congrArg (fun f : Spec (.of K) ⟶ X ↦ f (closedPoint (CommRingCat.of K))) h
    refine ⟨hy, fun a ↦ ?_⟩
    have : IsLocalHom (fixedPointStalkMap s hy ≫ ψ).hom := by
      rw [CommRingCat.hom_comp]; infer_instance
    have e : Spec.map (fixedPointStalkMap s hy ≫ ψ) ≫ X.fromSpecStalk _ =
        Spec.map ψ ≫ X.fromSpecStalk _ := by
      rw [Spec.map_comp, Category.assoc, ← fromSpecStalk_comp_eq, ← Category.assoc, hg, h]
    have e' := congrArg (fun f ↦ f.hom a) (specMap_comp_fromSpecStalk_injective e)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e'
    refine mem_maximalIdeal_of_map_eq_zero ψ.hom ?_
    rw [map_sub, e', sub_self]
  · rintro ⟨hy, ha⟩
    rw [← hg, Category.assoc, fromSpecStalk_comp_eq s hy, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext a
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [← sub_eq_zero, ← map_sub]
    exact map_eq_zero_of_mem_maximalIdeal ψ.hom (ha a)

/-- **Points of a fixed locus.** Let `ι : E → Y` be an equalizer of `𝟙` and an endomorphism `s`
of `Y` in the category of schemes over `S`. A point `x` of `Y` lies in the image of `ι` if and
only if `s(x) = x` and `s^♯ a - a ∈ 𝔪_x` for every `a ∈ 𝒪_{Y,x}`. -/
theorem mem_range_iff_of_isLimit {S : Scheme.{u}} {Y : Over S} (s : Y ⟶ Y) {E : Over S}
    (ι : E ⟶ Y) (w : ι ≫ 𝟙 Y = ι ≫ s) (hι : IsLimit (Fork.ofι ι w)) (x : Y.left) :
    x ∈ Set.range ι.left ↔ ∃ hx : s.left x = x,
      ∀ a, (fixedPointStalkMap s.left hx).hom a - a ∈ maximalIdeal (Y.left.presheaf.stalk x) := by
  constructor
  · rintro ⟨y, rfl⟩
    have hw : ι.left = ι.left ≫ s.left := by
      simpa using congrArg CommaMorphism.left w
    refine (comp_eq_self_iff s.left (E.left.fromSpecResidueField y ≫ ι.left) _ ?_).1 ?_
    · exact congrArg (fun p ↦ ι.left p) (Scheme.fromSpecResidueField_apply y _)
    · exact (Category.assoc _ _ _).trans (congrArg (fun f ↦ E.left.fromSpecResidueField y ≫ f)
        hw.symm)
  · intro h
    have hg : Y.left.fromSpecResidueField x ≫ s.left = Y.left.fromSpecResidueField x :=
      (comp_eq_self_iff s.left (Y.left.fromSpecResidueField x) x
        (Scheme.fromSpecResidueField_apply x _)).2 h
    let T : Over S := Over.mk (Y.left.fromSpecResidueField x ≫ Y.hom)
    let gT : T ⟶ Y := Over.homMk (Y.left.fromSpecResidueField x)
    have hgT : gT ≫ 𝟙 Y = gT ≫ s := by
      ext1
      simp [gT, hg]
    let l := hι.lift (Fork.ofι gT hgT)
    have hl : l ≫ ι = gT := Fork.IsLimit.lift_ι hι
    have h2 : (l ≫ ι).left = Y.left.fromSpecResidueField x := by rw [hl]; rfl
    refine ⟨l.left (closedPoint (Y.left.residueField x)), ?_⟩
    have h3 := congrArg (fun f : T.left ⟶ Y.left ↦ f (closedPoint (Y.left.residueField x))) h2
    exact h3.trans (Scheme.fromSpecResidueField_apply x _)

/-- The fixed-point multiplicity is nonzero exactly when `s(x) = x` and the difference ideal is
proper, i.e. contained in the maximal ideal. -/
theorem fixedPointMultiplicity_ne_zero_iff (s : X ⟶ X) (x : X) :
    fixedPointMultiplicity s x ≠ 0 ↔ ∃ hx : s x = x,
      ∀ a, (fixedPointStalkMap s hx).hom a - a ∈ maximalIdeal (X.presheaf.stalk x) := by
  unfold fixedPointMultiplicity
  split_ifs with hx
  · rw [Ne, Module.length_eq_zero_iff, Ideal.Quotient.subsingleton_iff]
    simp only [exists_prop_of_true hx]
    constructor
    · rintro h a
      exact Ideal.span_le.1 (IsLocalRing.le_maximalIdeal h) ⟨a, rfl⟩
    · rintro h htop
      refine (maximalIdeal.isMaximal (X.presheaf.stalk x)).ne_top (top_le_iff.1 ?_)
      rw [← htop, Ideal.span_le]
      rintro _ ⟨a, rfl⟩
      exact h a
  · simp [hx]

end Scheme

section Structure

variable {X : Scheme.{u}}

/-- The structure map `R → 𝒪_{X,x}` of a scheme `X` over `Spec R` at a point `x`. -/
noncomputable def stalkAlgebraMap {R : CommRingCat.{u}} (f : X ⟶ Spec R) (x : X) :
    R ⟶ X.presheaf.stalk x :=
  (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ (f x) trivial ≫ f.stalkMap x

lemma SpecMap_stalkAlgebraMap {R : CommRingCat.{u}} (f : X ⟶ Spec R) (x : X) :
    Spec.map (stalkAlgebraMap f x) = X.fromSpecStalk x ≫ f := by
  rw [stalkAlgebraMap, ← Category.assoc, Spec.map_comp, ← Spec.fromSpecStalk_eq,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- An endomorphism over `Spec R` fixes the image of `R` in the local ring at a fixed point. -/
lemma stalkAlgebraMap_comp_fixedPointStalkMap {R : CommRingCat.{u}} (f : X ⟶ Spec R)
    (s : X ⟶ X) (hs : s ≫ f = f) {x : X} (hx : s x = x) :
    stalkAlgebraMap f x ≫ fixedPointStalkMap s hx = stalkAlgebraMap f x := by
  apply Spec.map_injective
  rw [Spec.map_comp, SpecMap_stalkAlgebraMap, ← Category.assoc, ← fromSpecStalk_comp_eq,
    Category.assoc, hs]

lemma SpecMap_stalkAlgebraMap_comp_residue {R : CommRingCat.{u}} (f : X ⟶ Spec R) (x : X) :
    Spec.map (stalkAlgebraMap f x ≫ X.residue x) = X.fromSpecResidueField x ≫ f := by
  rw [Spec.map_comp, SpecMap_stalkAlgebraMap, ← Category.assoc]
  rfl

/-- At a closed point of a scheme locally of finite type over an algebraically closed field `k`,
the map `k → κ(x)` is surjective (Nullstellensatz). -/
lemma residue_stalkAlgebraMap_surjective {k : Type u} [Field k] [IsAlgClosed k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] {x : X} (hx : IsClosed {x}) :
    Function.Surjective (stalkAlgebraMap f x ≫ X.residue x).hom := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  have : IsFinite (X.fromSpecResidueField x ≫ f) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  rw [← SpecMap_stalkAlgebraMap_comp_residue, IsFinite.SpecMap_iff] at this
  exact (IsAlgClosed.ringHom_bijective_of_isIntegral _ this.to_isIntegral).2

/-- At a closed fixed point of a `k`-endomorphism of a scheme locally of finite type over an
algebraically closed field `k`, every element of the local ring is congruent modulo the maximal
ideal to an element fixed by `s^♯` (the image of a scalar). -/
lemma exists_fixed_sub_mem_maximalIdeal {k : Type u} [Field k] [IsAlgClosed k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (s : X ⟶ X) (hs : s ≫ f = f) {x : X}
    (hx : s x = x) (hxc : IsClosed {x}) (a : X.presheaf.stalk x) :
    ∃ c, (fixedPointStalkMap s hx).hom c = c ∧ a - c ∈ maximalIdeal (X.presheaf.stalk x) := by
  obtain ⟨l, hl⟩ := residue_stalkAlgebraMap_surjective f hxc (X.residue x a)
  refine ⟨(stalkAlgebraMap f x).hom l, ?_, ?_⟩
  · have := congrArg (fun φ ↦ φ.hom l) (stalkAlgebraMap_comp_fixedPointStalkMap f s hs hx)
    simpa using this
  · rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hl.symm

end Structure

section Identity

variable {X : Scheme.{u}}

/-- **An endomorphism of an integral scheme separated over a base is determined by its germ at
a fixed point.** Let `X` be integral and `q : X ⟶ Z` separated. An endomorphism `s` of `X` over `Z`
(`s ≫ q = q`) that fixes `x` and induces the identity `s^♯ = 𝟙` on `𝒪_{X,x}` is the identity. -/
theorem eq_id_of_fixedPointStalkMap_eq_id [IsIntegral X] {Z : Scheme.{u}} (q : X ⟶ Z)
    [IsSeparated q] (s : X ⟶ X) (hs : s ≫ q = q) {x : X} (hx : s x = x)
    (h : fixedPointStalkMap s hx = 𝟙 _) : s = 𝟙 X := by
  have e : X.fromSpecStalk x ≫ s = X.fromSpecStalk x ≫ 𝟙 X := by
    rw [fromSpecStalk_comp_eq s hx, h, Spec.map_id, Category.id_comp, Category.comp_id]
  obtain ⟨U, hxU, hU⟩ := spread_out_unique_of_isGermInjective' s (𝟙 X) e
  have : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense ⟨x, hxU⟩)
  exact ext_of_isDominant_of_isSeparated q (by rw [hs, Category.id_comp]) U.ι hU

/-- Under the hypotheses of `eq_id_of_fixedPointStalkMap_eq_id`, a nonidentity endomorphism has a
nonzero difference ideal at every fixed point. -/
theorem differenceIdeal_ne_bot [IsIntegral X] {Z : Scheme.{u}} (q : X ⟶ Z) [IsSeparated q]
    (s : X ⟶ X) (hs : s ≫ q = q) (hs1 : s ≠ 𝟙 X) {x : X} (hx : s x = x) :
    Ideal.span (Set.range fun a : X.presheaf.stalk x ↦ (fixedPointStalkMap s hx).hom a - a) ≠ ⊥ := by
  intro h
  refine hs1 (eq_id_of_fixedPointStalkMap_eq_id q s hs hx ?_)
  ext a
  have : (fixedPointStalkMap s hx).hom a - a = 0 := by
    rw [← Ideal.mem_bot, ← h]
    exact Ideal.subset_span ⟨a, rfl⟩
  simpa [sub_eq_zero] using this

end Identity

section LocalRings

/-- The length of a ring over itself is the length over `A` of `A / ker ψ`, for a surjective ring
map `ψ : A → B`. -/
lemma length_self_eq_length_quotient_ker {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B)
    (hψ : Function.Surjective ψ) :
    Module.length B B = Module.length A (A ⧸ RingHom.ker ψ) := by
  let := ψ.toAlgebra
  rw [← Module.length_eq_of_surjective (S := A) (R := B) (M := B) hψ]
  exact ((Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B) hψ).toLinearEquiv.length_eq).symm

/-- **Local points of a fixed locus.** Let `ι : E → Y` be an equalizer of `𝟙` and an
endomorphism `s` of `Y` in the category of schemes over `S`, injective on points, and let `y` be a
point of `E`. Every local homomorphism `π : 𝒪_{Y,ι(y)} → R` to a local ring with `π ∘ s^♯ = π`
factors through the stalk map `𝒪_{Y,ι(y)} → 𝒪_{E,y}`. -/
theorem exists_stalkMap_comp_eq_of_isLimit {S : Scheme.{u}} {Y : Over S} (s : Y ⟶ Y)
    {E : Over S} (ι : E ⟶ Y) (w : ι ≫ 𝟙 Y = ι ≫ s) (hι : IsLimit (Fork.ofι ι w))
    (hinj : Function.Injective ι.left.base) (y : E.left) (hx : s.left (ι.left y) = ι.left y)
    {R : CommRingCat.{u}} [IsLocalRing R] (π : Y.left.presheaf.stalk (ι.left y) ⟶ R)
    [IsLocalHom π.hom] (hπ : fixedPointStalkMap s.left hx ≫ π = π) :
    ∃ χ : E.left.presheaf.stalk y ⟶ R, ι.left.stalkMap y ≫ χ = π := by
  let g := Spec.map π ≫ Y.left.fromSpecStalk (ι.left y)
  have hg : g ≫ s.left = g := by
    simp only [g, Category.assoc]
    rw [fromSpecStalk_comp_eq s.left hx, ← Category.assoc, ← Spec.map_comp, hπ]
  let T : Over S := Over.mk (g ≫ Y.hom)
  let gT : T ⟶ Y := Over.homMk g
  have hgT : gT ≫ 𝟙 Y = gT ≫ s := by
    ext1
    simp [gT, hg]
  let l := hι.lift (Fork.ofι gT hgT)
  have hl : l ≫ ι = gT := Fork.IsLimit.lift_ι hι
  have h2 : l.left ≫ ι.left = g := by
    have := congrArg CommaMorphism.left hl
    simpa [gT] using this
  have hp : l.left (closedPoint R) = y := by
    apply hinj
    have h3 := congrArg (fun f : Spec R ⟶ Y.left ↦ f (closedPoint R)) h2
    refine h3.trans ?_
    show Y.left.fromSpecStalk _ (Spec.map π (closedPoint R)) = _
    rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]
  let χ := Scheme.stalkClosedPointTo l.left
  let e := E.left.presheaf.stalkSpecializes (specializes_of_eq hp)
  refine ⟨e ≫ χ, ?_⟩
  have he : IsLocalHom e.hom := isLocalHom_stalkSpecializes_of_eq hp
  have hχ : IsLocalHom χ.hom := Scheme.isLocalHom_stalkClosedPointTo _
  have hec : IsLocalHom (e ≫ χ).hom := by
    rw [CommRingCat.hom_comp]; infer_instance
  have : IsLocalHom (ι.left.stalkMap y ≫ e ≫ χ).hom := by
    rw [CommRingCat.hom_comp]; infer_instance
  apply specMap_comp_fromSpecStalk_injective
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc (Spec.map e),
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk, ← Category.assoc,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk, h2]

/-- **Local rings of a fixed locus.** Let `ι : E → Y` be an equalizer of `𝟙` and an endomorphism
`s` of `Y` in the category of schemes over `S`, injective on points. At every point `y` of `E`,
the kernel of the stalk map `𝒪_{Y,ι(y)} → 𝒪_{E,y}` is the difference ideal
`(s^♯ a - a : a ∈ 𝒪_{Y,ι(y)})`. -/
theorem ker_stalkMap_eq_of_isLimit {S : Scheme.{u}} {Y : Over S} (s : Y ⟶ Y) {E : Over S}
    (ι : E ⟶ Y) (w : ι ≫ 𝟙 Y = ι ≫ s) (hι : IsLimit (Fork.ofι ι w))
    (hinj : Function.Injective ι.left.base) (y : E.left) (hx : s.left (ι.left y) = ι.left y) :
    RingHom.ker (ι.left.stalkMap y).hom = Ideal.span (Set.range fun a ↦
      (fixedPointStalkMap s.left hx).hom a - a) := by
  have hw : ι.left = ι.left ≫ s.left := by
    simpa using congrArg CommaMorphism.left w
  set I := Ideal.span (Set.range fun a ↦ (fixedPointStalkMap s.left hx).hom a - a) with hI
  apply le_antisymm
  · have hIm : I ≤ maximalIdeal _ := by
      obtain ⟨hx', ha⟩ := (mem_range_iff_of_isLimit s ι w hι (ι.left y)).1 ⟨y, rfl⟩
      rw [hI, Ideal.span_le]
      rintro _ ⟨a, rfl⟩
      exact ha a
    have hItop : I ≠ ⊤ := fun h ↦
      (maximalIdeal.isMaximal _).ne_top (top_le_iff.1 (h ▸ hIm))
    let R : CommRingCat.{u} := CommRingCat.of (Y.left.presheaf.stalk (ι.left y) ⧸ I)
    have : Nontrivial R := Ideal.Quotient.nontrivial_iff.2 hItop
    have : IsLocalRing R := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
    let π : Y.left.presheaf.stalk (ι.left y) ⟶ R := CommRingCat.ofHom (Ideal.Quotient.mk I)
    have : IsLocalHom π.hom :=
      IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have hφπ : fixedPointStalkMap s.left hx ≫ π = π := by
      ext a
      exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨a, rfl⟩)
    obtain ⟨χ, hχ⟩ := exists_stalkMap_comp_eq_of_isLimit s ι w hι hinj y hx π hφπ
    intro a ha
    rw [RingHom.mem_ker] at ha
    have h4 := congrArg (fun f ↦ f.hom a) hχ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, ha, map_zero] at h4
    exact Ideal.Quotient.eq_zero_iff_mem.1 h4.symm
  · have : IsLocalHom (fixedPointStalkMap s.left hx ≫ ι.left.stalkMap y).hom := by
      rw [CommRingCat.hom_comp]; infer_instance
    have hφψ : fixedPointStalkMap s.left hx ≫ ι.left.stalkMap y = ι.left.stalkMap y := by
      apply specMap_comp_fromSpecStalk_injective
      rw [Spec.map_comp, Category.assoc, ← fromSpecStalk_comp_eq, ← Category.assoc,
        Scheme.SpecMap_stalkMap_fromSpecStalk, Category.assoc, ← hw]
    rw [hI, Ideal.span_le]
    rintro _ ⟨a, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero]
    have := congrArg (fun f ↦ f.hom a) hφψ
    simpa using this

/-- **Lengths of the local rings of a fixed locus.** In the situation of
`ker_stalkMap_eq_of_isLimit`, assume that `ι` is a closed immersion, and let `h : Z → E` be an
open immersion. Then the local ring of `Z` at `z` has length, over itself, the fixed-point
multiplicity of `s` at `ι(h(z))`. -/
theorem length_stalk_eq_fixedPointMultiplicity {S : Scheme.{u}} {Y : Over S} (s : Y ⟶ Y)
    {E : Over S} (ι : E ⟶ Y) (w : ι ≫ 𝟙 Y = ι ≫ s) (hι : IsLimit (Fork.ofι ι w))
    [IsClosedImmersion ι.left] {Z : Scheme.{u}} (h : Z ⟶ E.left) [IsOpenImmersion h] (z : Z) :
    Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z) =
      fixedPointMultiplicity s.left (ι.left (h z)) := by
  have hx : s.left (ι.left (h z)) = ι.left (h z) :=
    ((mem_range_iff_of_isLimit s ι w hι (ι.left (h z))).1 ⟨h z, rfl⟩).1
  have hbij := ConcreteCategory.bijective_of_isIso (h.stalkMap z)
  have hsurj : Function.Surjective (ι.left.stalkMap (h z) ≫ h.stalkMap z).hom := by
    rw [CommRingCat.hom_comp]
    exact hbij.2.comp (ι.left.stalkMap_surjective (h z))
  rw [length_self_eq_length_quotient_ker _ hsurj, CommRingCat.hom_comp,
    RingHom.ker_comp_of_injective _ hbij.1,
    ker_stalkMap_eq_of_isLimit s ι w hι ι.left.isClosedEmbedding.injective (h z) hx]
  unfold fixedPointMultiplicity
  simp only [hx, ↓reduceDIte]

end LocalRings

section Curve

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- A non-closed point of a quasi-compact smooth integral curve is its generic point. -/
lemma eq_genericPoint_of_not_isClosed [SmoothOfRelativeDimension 1 f] [QuasiCompact f]
    [IsIntegral X] {x : X} (hx : ¬ IsClosed {x}) : x = genericPoint X := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  refine Scheme.eq_genericPoint_of_coheight_eq_zero ?_
  have h1 := Scheme.coheight_le_one_of_smoothOfRelativeDimension_one f x
  have h2 : Order.coheight x ≠ 1 := fun h ↦ hx (Scheme.isClosed_of_coheight_eq_one f h)
  exact Order.lt_one_iff.mp (lt_of_le_of_ne h1 h2)

lemma maximalIdeal_stalk_genericPoint_eq_bot [IsIntegral X] :
    maximalIdeal (X.presheaf.stalk (genericPoint X)) = ⊥ :=
  IsLocalRing.isField_iff_maximalIdeal_eq.1 (Field.toIsField X.functionField)

/-- **Fixed-point multiplicities are finite.** For a nonidentity endomorphism `s` over `k` of a
quasi-compact separated smooth integral curve over a field `k`, the multiplicity at each fixed
point is finite: at a closed point the local ring is a discrete valuation ring and the
difference ideal is nonzero; at the generic point the local ring is a field and the difference
ideal is the unit ideal, so the multiplicity is `0`. -/
theorem fixedPointMultiplicity_ne_top [SmoothOfRelativeDimension 1 f] [QuasiCompact f]
    [IsSeparated f] [IsIntegral X] (s : X ⟶ X) (hs : s ≫ f = f) (hs1 : s ≠ 𝟙 X) {x : X}
    (hx : s x = x) : fixedPointMultiplicity s x ≠ ⊤ := by
  have hI := differenceIdeal_ne_bot f s hs hs1 hx
  unfold fixedPointMultiplicity
  simp only [hx, ↓reduceDIte]
  by_cases hxc : IsClosed {x}
  · have hcoh := Scheme.coheight_eq_one_of_isClosed f hxc
    have := Scheme.isDiscreteValuationRing_stalk_of_coheight_eq_one f hcoh
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk x)
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖ
    rw [hn, ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
    exact ENat.natCast_ne_top n
  · obtain rfl := eq_genericPoint_of_not_isClosed f hxc
    have htop : Ideal.span (Set.range fun a : X.presheaf.stalk (genericPoint X) ↦
        (fixedPointStalkMap s hx).hom a - a) = ⊤ := by
      by_contra h
      exact hI (eq_bot_iff.2 ((IsLocalRing.le_maximalIdeal h).trans
        (maximalIdeal_stalk_genericPoint_eq_bot (X := X)).le))
    rw [htop]
    have : Subsingleton (X.presheaf.stalk (genericPoint X) ⧸
        (⊤ : Ideal (X.presheaf.stalk (genericPoint X)))) :=
      Ideal.Quotient.subsingleton_iff.2 rfl
    rw [Module.length_eq_zero_iff.2 inferInstance]
    exact ENat.zero_ne_top

/-- Points of positive fixed-point multiplicity of a nonidentity endomorphism of a curve are
closed. -/
theorem isClosed_of_fixedPointMultiplicity_ne_zero [SmoothOfRelativeDimension 1 f] [QuasiCompact f]
    [IsSeparated f] [IsIntegral X] (s : X ⟶ X) (hs : s ≫ f = f) (hs1 : s ≠ 𝟙 X) {x : X}
    (hx : fixedPointMultiplicity s x ≠ 0) : IsClosed {x} := by
  obtain ⟨hx, ha⟩ := (fixedPointMultiplicity_ne_zero_iff s x).1 hx
  by_contra hxc
  obtain rfl := eq_genericPoint_of_not_isClosed f hxc
  refine differenceIdeal_ne_bot f s hs hs1 hx (eq_bot_iff.2 ?_)
  rw [← maximalIdeal_stalk_genericPoint_eq_bot (X := X), Ideal.span_le]
  rintro _ ⟨a, rfl⟩
  exact ha a

/-- **The uniformizer formula** (Serre, *Local Fields*, IV §1). At a closed fixed point `x` of a
`k`-endomorphism `s` of a scheme locally of finite type over an algebraically closed field `k`,
if the maximal ideal of `𝒪_{X,x}` is generated by `t`, then the difference ideal is generated by
`s^♯ t - t`, so the fixed-point multiplicity is the length of `𝒪_{X,x} / (s^♯ t - t)`. -/
theorem fixedPointMultiplicity_eq_length [IsAlgClosed k] [LocallyOfFiniteType f] (s : X ⟶ X)
    (hs : s ≫ f = f) {x : X} (hx : s x = x) (hxc : IsClosed {x}) (t : X.presheaf.stalk x)
    (ht : maximalIdeal (X.presheaf.stalk x) = Ideal.span {t}) :
    fixedPointMultiplicity s x = Module.length (X.presheaf.stalk x)
      (X.presheaf.stalk x ⧸ Ideal.span {(fixedPointStalkMap s hx).hom t - t}) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have h := Langlands.CommutativeAlgebra.DifferenceIdeal.differenceIdeal_eq_span_singleton ht
    (exists_fixed_sub_mem_maximalIdeal f s hs hx hxc)
  unfold Langlands.CommutativeAlgebra.DifferenceIdeal.differenceIdeal at h
  unfold fixedPointMultiplicity
  simp only [hx, ↓reduceDIte]
  rw [h]

end Curve

section Over

/-- **Any presentation of a fixed locus is a closed immersion.** Over a separated `S`-scheme
`Y`, the inclusion of an equalizer of two `S`-morphisms `f g : X → Y` is a closed immersion. -/
theorem isClosedImmersion_left_of_isLimit {S : Scheme.{u}} {X Y : Over S} [IsSeparated Y.hom]
    {f g : X ⟶ Y} {E : Over S} (ι : E ⟶ X) (w : ι ≫ f = ι ≫ g)
    (hι : IsLimit (Fork.ofι ι w)) : IsClosedImmersion ι.left := by
  let e := hι.conePointUniqueUpToIso (equalizerIsEqualizer f g)
  have h : e.hom ≫ equalizer.ι f g = ι :=
    IsLimit.conePointUniqueUpToIso_hom_comp hι (equalizerIsEqualizer f g) WalkingParallelPair.zero
  have h' : e.hom.left ≫ (equalizer.ι f g).left = ι.left := by
    rw [← Over.comp_left, h]
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
  rw [← h']
  infer_instance

/-- **Points of a fixed locus, in terms of multiplicities.** The image of any equalizer
`ι : E → Y` of `𝟙` and an endomorphism `s` of `Y` over `S` is the set of fixed points of `s` of
nonzero multiplicity. -/
theorem mem_range_iff_fixedPointMultiplicity_ne_zero {S : Scheme.{u}} {Y : Over S} (s : Y ⟶ Y)
    {E : Over S} (ι : E ⟶ Y) (w : ι ≫ 𝟙 Y = ι ≫ s) (hι : IsLimit (Fork.ofι ι w)) (x : Y.left) :
    x ∈ Set.range ι.left.base ↔ s.left x = x ∧ fixedPointMultiplicity s.left x ≠ 0 := by
  rw [fixedPointMultiplicity_ne_zero_iff]
  refine (mem_range_iff_of_isLimit s ι w hι x).trans ⟨fun ⟨hx, h⟩ ↦ ⟨hx, hx, h⟩, fun ⟨_, h⟩ ↦ h⟩

variable {k : Type u} [Field k] {C : Over (Spec (.of k))}

lemma left_ne_id_of_ne_id {σ : C ⟶ C} (hσ : σ ≠ 𝟙 C) : σ.left ≠ 𝟙 C.left :=
  fun h ↦ hσ (Over.OverMorphism.ext (by simpa using h))

/-- **Finiteness of the fixed-point support.** A nonidentity endomorphism over `k` of a proper
smooth integral curve over a field `k` has only finitely many fixed points of nonzero
multiplicity. -/
theorem finite_setOf_fixedPointMultiplicity_ne_zero [SmoothOfRelativeDimension 1 C.hom]
    [IsProper C.hom] [IsIntegral C.left] (σ : C ⟶ C) (hσ : σ ≠ 𝟙 C) :
    {x : C.left | σ.left x = x ∧ fixedPointMultiplicity σ.left x ≠ 0}.Finite := by
  have hs : σ.left ≫ C.hom = C.hom := Over.w σ
  have hι := equalizerIsEqualizer (𝟙 C) σ
  have hset : Set.range (equalizer.ι (𝟙 C) σ).left.base =
      {x : C.left | σ.left x = x ∧ fixedPointMultiplicity σ.left x ≠ 0} :=
    Set.ext fun x ↦ mem_range_iff_fixedPointMultiplicity_ne_zero σ _ _ hι x
  rw [← hset]
  refine Scheme.finite_of_isClosed_of_forall_isClosed_singleton C.hom
    (equalizer.ι (𝟙 C) σ).left.isClosedEmbedding.isClosed_range ?_
  intro z hz
  rw [hset] at hz
  exact isClosed_of_fixedPointMultiplicity_ne_zero C.hom σ.left hs (left_ne_id_of_ne_id hσ) hz.2

end Over

end Langlands.Henniart.Laumon
