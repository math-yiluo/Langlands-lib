import Langlands.Ngo.CameralConjugator
import Langlands.Ngo.ToralCentralizerProof
import Langlands.GroupScheme.AffinePointFaithfullyFlatDescent

/-! # The toral part of an element centralizing the Kostant section at a regular toral point -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Langlands.Ngo

section Pushout

variable {k : Type u} [Field k]

/-- Two `k`-algebra maps out of `A`, one of them faithfully flat, have a common extension
that is faithfully flat over the target of the other: the tensor product. -/
theorem exists_faithfullyFlat_pushout {A A' A₁ : Type u} [CommRing A] [Algebra k A]
    [CommRing A'] [Algebra k A'] [CommRing A₁] [Algebra k A₁]
    (f : A →ₐ[k] A') (f₁ : A →ₐ[k] A₁) (hf₁ : f₁.toRingHom.FaithfullyFlat) :
    ∃ (A'' : Type u) (_ : CommRing A'') (_ : Algebra k A'') (i : A' →ₐ[k] A'')
      (i₁ : A₁ →ₐ[k] A''), i.toRingHom.FaithfullyFlat ∧ i.comp f = i₁.comp f₁ := by
  let : Algebra A A' := f.toRingHom.toAlgebra
  let : Algebra A A₁ := f₁.toRingHom.toAlgebra
  have : Module.FaithfullyFlat A A₁ := hf₁
  have hff : Module.FaithfullyFlat A' (A' ⊗[A] A₁) := inferInstance
  let : Algebra k (A' ⊗[A] A₁) :=
    ((algebraMap A' (A' ⊗[A] A₁)).comp (algebraMap k A')).toAlgebra
  have hc : ∀ c : A, f c ⊗ₜ[A] (1 : A₁) = (1 : A') ⊗ₜ[A] f₁ c := fun c =>
    Algebra.TensorProduct.tmul_one_eq_one_tmul (R := A) (A := A') (B := A₁) c
  let i : A' →ₐ[k] A' ⊗[A] A₁ :=
    { algebraMap A' (A' ⊗[A] A₁) with commutes' := fun _ => rfl }
  let i₁ : A₁ →ₐ[k] A' ⊗[A] A₁ :=
    { (Algebra.TensorProduct.includeRight (R := A) (A := A') (B := A₁)).toRingHom with
      commutes' := fun r => by
        change (1 : A') ⊗ₜ[A] algebraMap k A₁ r = algebraMap k A' r ⊗ₜ[A] (1 : A₁)
        rw [← f₁.commutes, ← f.commutes, hc] }
  refine ⟨A' ⊗[A] A₁, inferInstance, inferInstance, i, i₁, ?_, ?_⟩
  · exact RingHom.faithfullyFlat_algebraMap_iff.mpr hff
  · ext c
    exact hc c

end Pushout

section Tangent

variable {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {A : Type u} [CommRing A] [Algebra k A]

/-- On a split torus a tangent vector is determined by its coordinates. -/
theorem IsToralTangent.eq_of_isSplitTorus (hT : IsSplitTorus T.toGrp)
    {ξ ξ' : lieKernel T.toGrp A} {x : toralAlgebra k (characterLattice T) →ₐ[k] A}
    (h : IsToralTangent ξ x) (h' : IsToralTangent ξ' x) : ξ = ξ' := by
  obtain ⟨e, he, -⟩ := toralTangent k T hT
  exact (e A).injective (((he A ξ).unique h).trans ((he A ξ').unique h').symm)

/-- On a split torus every point of the toral cover is the coordinate point of a tangent
vector. -/
theorem exists_isToralTangent (hT : IsSplitTorus T.toGrp)
    (x : toralAlgebra k (characterLattice T) →ₐ[k] A) :
    ∃ ξ : lieKernel T.toGrp A, IsToralTangent ξ x := by
  obtain ⟨e, he, -⟩ := toralTangent k T hT
  refine ⟨(e A).symm x, ?_⟩
  have h := he A ((e A).symm x)
  rwa [Equiv.apply_symm_apply] at h

end Tangent

section ToralPart

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)
  (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G)
  {A : Type u} [CommRing A] [Algebra k A] {B : Type u} [CommRing B] [Algebra k B]

/-- The value of `ε` at the image in the invariant quotient of a point `x` of the toral
cover. -/
abbrev sectionValue (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A) :
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ Lie.vectorScheme G :=
  (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (x.comp (toralInvariants k p.rootDatum).val)).op ≫ ε

theorem sectionValue_comp (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A)
    (f : A →ₐ[k] B) :
    sectionValue p ε (f.comp x) =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom f).op ≫ sectionValue p ε x := by
  rw [← Category.assoc, ← Functor.map_comp]
  rfl

/-- `g` conjugates the toral tangent vector with coordinates `x` to the value of `ε` at
the image of `x` in the invariant quotient. -/
def IsSectionConjugator (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A)
    (g : Lie.AffinePoints G A) : Prop :=
  ∃ ξ : lieKernel p.torus.toGrp A, IsToralTangent ξ x ∧
    Lie.vectorPoints G A (G.adjoint A g (toralVector p ξ)) = sectionValue p ε x

/-- Change of coefficients commutes with conjugating a point of the torus. -/
theorem affineMap_conj (f : A →ₐ[k] B) (g : Lie.AffinePoints G A)
    (t : Lie.AffinePoints p.torus.toGrp A) :
    Lie.affineMap G f (g * (t ≫ p.inclusion.hom.hom) * g⁻¹) =
      Lie.affineMap G f g * (Lie.affineMap p.torus.toGrp f t ≫ p.inclusion.hom.hom) *
        (Lie.affineMap G f g)⁻¹ := by
  rw [map_mul, map_mul, map_inv]
  congr 2

variable {p ε}

theorem IsSectionConjugator.map {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}
    {g : Lie.AffinePoints G A} (h : IsSectionConjugator p ε x g) (f : A →ₐ[k] B) :
    IsSectionConjugator p ε (f.comp x) (Lie.affineMap G f g) := by
  obtain ⟨ξ, hξ, hg⟩ := h
  refine ⟨lieKernelMap p.torus.toGrp f ξ, hξ.map f, ?_⟩
  rw [toralVector_map, sectionValue_comp, ← hg, ← Lie.vectorPoints_naturality]
  congr 1
  exact (adjoint_naturality G f g (toralVector p ξ)).symm

/-- Two conjugators differ by a point of the torus. -/
theorem IsSectionConjugator.exists_torus (hc : GoodCharacteristic k p.base)
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}
    (hx : IsUnit (x (rootDiscriminant k p.rootDatum).val)) {g g' : Lie.AffinePoints G A}
    (h : IsSectionConjugator p ε x g) (h' : IsSectionConjugator p ε x g') :
    ∃ s : Lie.AffinePoints p.torus.toGrp A, s ≫ p.inclusion.hom.hom = g⁻¹ * g' := by
  obtain ⟨ξ, hξ, hg⟩ := h
  obtain ⟨ξ', hξ', hg'⟩ := h'
  have hξξ : ξ = ξ' := IsToralTangent.eq_of_isSplitTorus p.isSplitTorus hξ hξ'
  subst hξξ
  have he : adjoint G A g (toralVector p ξ) = adjoint G A g' (toralVector p ξ) :=
    (Lie.vectorPoints G A).injective (hg.trans hg'.symm)
  have hfix : adjoint G A (g⁻¹ * g') (toralVector p ξ) = toralVector p ξ := by
    rw [map_mul, Module.End.mul_apply, ← he, ← Module.End.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Module.End.one_apply]
  obtain ⟨s, hs, -⟩ := (toralCentralizer.fixed_iff hc hξ hx (g⁻¹ * g')).1 hfix
  exact ⟨s, hs⟩

/-- Conjugating a point of the torus by a conjugator does not depend on the conjugator. -/
theorem IsSectionConjugator.conj_eq (hc : GoodCharacteristic k p.base)
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}
    (hx : IsUnit (x (rootDiscriminant k p.rootDatum).val)) {g g' : Lie.AffinePoints G A}
    (h : IsSectionConjugator p ε x g) (h' : IsSectionConjugator p ε x g')
    (t : Lie.AffinePoints p.torus.toGrp A) :
    g * (t ≫ p.inclusion.hom.hom) * g⁻¹ = g' * (t ≫ p.inclusion.hom.hom) * g'⁻¹ := by
  obtain ⟨s, hs⟩ := h.exists_torus hc hx h'
  have hg' : g' = g * (s ≫ p.inclusion.hom.hom) := by rw [hs, mul_inv_cancel_left]
  have hcomm : (s ≫ p.inclusion.hom.hom) * (t ≫ p.inclusion.hom.hom) =
      (t ≫ p.inclusion.hom.hom) * (s ≫ p.inclusion.hom.hom) := by
    rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm s t]
  rw [hg']
  calc g * (t ≫ p.inclusion.hom.hom) * g⁻¹
      = g * ((t ≫ p.inclusion.hom.hom) * (s ≫ p.inclusion.hom.hom)) *
          (s ≫ p.inclusion.hom.hom)⁻¹ * g⁻¹ := by group
    _ = g * ((s ≫ p.inclusion.hom.hom) * (t ≫ p.inclusion.hom.hom)) *
          (s ≫ p.inclusion.hom.hom)⁻¹ * g⁻¹ := by rw [hcomm]
    _ = g * (s ≫ p.inclusion.hom.hom) * (t ≫ p.inclusion.hom.hom) *
          (g * (s ≫ p.inclusion.hom.hom))⁻¹ := by group

/-- The point of the torus conjugate to a given element is unique. -/
theorem IsSectionConjugator.toral_unique (hc : GoodCharacteristic k p.base)
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}
    (hx : IsUnit (x (rootDiscriminant k p.rootDatum).val)) {g g' : Lie.AffinePoints G A}
    (h : IsSectionConjugator p ε x g) (h' : IsSectionConjugator p ε x g')
    {t t' : Lie.AffinePoints p.torus.toGrp A}
    (ht : g * (t ≫ p.inclusion.hom.hom) * g⁻¹ = g' * (t' ≫ p.inclusion.hom.hom) * g'⁻¹) :
    t = t' := by
  rw [h.conj_eq hc hx h' t] at ht
  have : Mono p.inclusion.hom.hom := p.isMaximalTorus.2.1.mono_overHom
  exact (cancel_mono p.inclusion.hom.hom).mp (mul_left_cancel (mul_right_cancel ht))

/-- An element fixing the section value is conjugate, by any conjugator, to a point of the
torus. -/
theorem IsSectionConjugator.exists_conj {b : SchemeAction G (Lie.vectorScheme G)}
    (hb : Lie.RepresentsAdjoint G b) (hc : GoodCharacteristic k p.base)
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}
    (hx : IsUnit (x (rootDiscriminant k p.rootDatum).val)) {g : Lie.AffinePoints G A}
    (h : IsSectionConjugator p ε x g) {a : Lie.AffinePoints G A}
    (ha : b.act a (sectionValue p ε x) = sectionValue p ε x) :
    ∃ t : Lie.AffinePoints p.torus.toGrp A, a = g * (t ≫ p.inclusion.hom.hom) * g⁻¹ := by
  obtain ⟨ξ, hξ, hg⟩ := h
  rw [← hg, hb] at ha
  obtain ⟨t, ht, -⟩ :=
    (toralCentralizer.conjugate_iff hc hξ hx g a).1 ((Lie.vectorPoints G A).injective ha)
  exact ⟨t, by rw [ht]; group⟩

/-- **Toral part.** An element `a` fixing the value of the Kostant section at a regular
point `x` of the toral cover has a point `t` of the torus such that, after any change of
coefficients `f`, every conjugator `g` of the toral vector into the section satisfies
`f a = g (f t) g⁻¹`. -/
theorem exists_toralPart {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    (hc : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A)
    (hx : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    (a : Lie.AffinePoints G A) (ha : b.act a (sectionValue p ε x) = sectionValue p ε x) :
    ∃ t : Lie.AffinePoints p.torus.toGrp A, ∀ (A' : Type u) [CommRing A'] [Algebra k A']
      (f : A →ₐ[k] A') (g : Lie.AffinePoints G A'), IsSectionConjugator p ε (f.comp x) g →
        Lie.affineMap G f a =
          g * (Lie.affineMap p.torus.toGrp f t ≫ p.inclusion.hom.hom) * g⁻¹ := by
  obtain ⟨ξ, hξ⟩ := exists_isToralTangent p.isSplitTorus x
  obtain ⟨A₁, _, _, f₁, hf₁, g₁, hg₁⟩ := exists_faithfullyFlat_conjugator hc hb hχ hε x hx ξ hξ
  have h₁ : IsSectionConjugator p ε (f₁.comp x) g₁ := ⟨_, hξ.map f₁, hg₁⟩
  have hau : ∀ {A' : Type u} [CommRing A'] [Algebra k A'] (f : A →ₐ[k] A'),
      b.act (Lie.affineMap G f a) (sectionValue p ε (f.comp x)) =
        sectionValue p ε (f.comp x) := by
    intro A' _ _ f
    rw [sectionValue_comp, Lie.affineMap_apply, ← b.naturality, ha]
  obtain ⟨t₁, ht₁⟩ := h₁.exists_conj hb hc (hx.map f₁) (hau f₁)
  obtain ⟨t, rfl⟩ : ∃ t : Lie.AffinePoints p.torus.toGrp A,
      Lie.affineMap p.torus.toGrp f₁ t = t₁ := by
    refine AffinePointDescent.exists_affinePointMap_eq p.torus.toGrp (CommAlgCat.ofHom f₁) hf₁
      t₁ ?_
    intro Z α β hαβ
    have hαβ' : α.hom.comp f₁ = β.hom.comp f₁ := congrArg CommAlgCat.Hom.hom hαβ
    have hα := h₁.map α.hom
    have hβ := h₁.map β.hom
    have hx' : β.hom.comp (f₁.comp x) = α.hom.comp (f₁.comp x) := by
      rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hαβ']
    rw [hx'] at hβ
    have hab : Lie.affineMap G α.hom (Lie.affineMap G f₁ a) =
        Lie.affineMap G β.hom (Lie.affineMap G f₁ a) := by
      rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, hαβ']
    rw [ht₁, affineMap_conj, affineMap_conj] at hab
    exact hα.toral_unique hc (hx.map (α.hom.comp f₁)) hβ hab
  refine ⟨t, fun A' _ _ f g hg => ?_⟩
  obtain ⟨A'', _, _, i, i₁, hi, hii⟩ := exists_faithfullyFlat_pushout f f₁ hf₁
  apply AffinePointDescent.affinePointMap_injective G (CommAlgCat.ofHom i) hi
  change Lie.affineMap G i (Lie.affineMap G f a) =
    Lie.affineMap G i (g * (Lie.affineMap p.torus.toGrp f t ≫ p.inclusion.hom.hom) * g⁻¹)
  have hig := hg.map i
  have hi₁ := h₁.map i₁
  have hx₁ : i₁.comp (f₁.comp x) = i.comp (f.comp x) := by
    rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hii]
  rw [hx₁] at hi₁
  have e₁ : Lie.affineMap G i (Lie.affineMap G f a) =
      Lie.affineMap G i₁ (Lie.affineMap G f₁ a) := by
    rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, hii]
  have e₂ : Lie.affineMap p.torus.toGrp i (Lie.affineMap p.torus.toGrp f t) =
      Lie.affineMap p.torus.toGrp i₁ (Lie.affineMap p.torus.toGrp f₁ t) := by
    rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, hii]
  rw [e₁, ht₁, affineMap_conj, affineMap_conj, e₂]
  exact hi₁.conj_eq hc (hx.map (i.comp f)) hig _

variable (p ε) in
/-- `t` is a toral part of `a` at `x`: after every change of coefficients `f`, every
conjugator `g` of the toral vector into the section satisfies `f a = g (f t) g⁻¹`. -/
def IsToralPart (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A)
    (a : Lie.AffinePoints G A) (t : Lie.AffinePoints p.torus.toGrp A) : Prop :=
  ∀ (A' : Type u) [CommRing A'] [Algebra k A'] (f : A →ₐ[k] A') (g : Lie.AffinePoints G A'),
    IsSectionConjugator p ε (f.comp x) g →
      Lie.affineMap G f a = g * (Lie.affineMap p.torus.toGrp f t ≫ p.inclusion.hom.hom) * g⁻¹

/-- Toral parts exist at regular points of the toral cover. -/
theorem exists_isToralPart {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    (hc : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A)
    (hx : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    (a : Lie.AffinePoints G A) (ha : b.act a (sectionValue p ε x) = sectionValue p ε x) :
    ∃ t, IsToralPart p ε x a t :=
  exists_toralPart hc hb hχ hε x hx a ha

/-- Toral parts are compatible with change of coefficients. -/
theorem IsToralPart.map {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}
    {a : Lie.AffinePoints G A} {t : Lie.AffinePoints p.torus.toGrp A}
    (h : IsToralPart p ε x a t) (f : A →ₐ[k] B) :
    IsToralPart p ε (f.comp x) (Lie.affineMap G f a) (Lie.affineMap p.torus.toGrp f t) := by
  intro A' _ _ f' g hg
  rw [← AlgHom.comp_assoc] at hg
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  exact h A' (f'.comp f) g hg

/-- Toral parts are multiplicative. -/
theorem IsToralPart.mul {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}
    {a a' : Lie.AffinePoints G A} {t t' : Lie.AffinePoints p.torus.toGrp A}
    (h : IsToralPart p ε x a t) (h' : IsToralPart p ε x a' t') :
    IsToralPart p ε x (a * a') (t * t') := by
  intro A' _ _ f g hg
  rw [map_mul, map_mul, h A' f g hg, h' A' f g hg, MonObj.mul_comp]
  group

/-- At a regular point of the toral cover, the toral part is unique. -/
theorem IsToralPart.unique {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    (hc : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] A}
    (hx : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    {a : Lie.AffinePoints G A} {t t' : Lie.AffinePoints p.torus.toGrp A}
    (h : IsToralPart p ε x a t) (h' : IsToralPart p ε x a t') : t = t' := by
  obtain ⟨ξ, hξ⟩ := exists_isToralTangent p.isSplitTorus x
  obtain ⟨A₁, _, _, f₁, hf₁, g₁, hg₁⟩ := exists_faithfullyFlat_conjugator hc hb hχ hε x hx ξ hξ
  have h₁ : IsSectionConjugator p ε (f₁.comp x) g₁ := ⟨_, hξ.map f₁, hg₁⟩
  apply AffinePointDescent.affinePointMap_injective p.torus.toGrp (CommAlgCat.ofHom f₁) hf₁
  change Lie.affineMap p.torus.toGrp f₁ t = Lie.affineMap p.torus.toGrp f₁ t'
  exact h₁.toral_unique hc (hx.map f₁) h₁ ((h A₁ f₁ g₁ h₁).symm.trans (h' A₁ f₁ g₁ h₁))

end ToralPart

end Langlands.Ngo
