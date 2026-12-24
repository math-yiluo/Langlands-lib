import Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof
import Langlands.Endoscopy.TransferFactor.EndoscopicCentralizerReductionProof
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Torus.FrobeniusConjugate
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.IntegralModel.InnerSemilinearCoherence
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.FiniteOrderStableTorusReduction
import Langlands.GroupScheme.RepresentedSubgroup
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.GroupScheme.Absolute.CocharacterDescentGroup

/-! # Galois descent of a conjugation between maximal tori -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

section Points

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- `basePoints` is the comparison `baseChangeCoeffEquiv` of rational points of `G_K` with
`K`-points of `G`. -/
theorem basePoints_eq_baseChangeCoeffEquiv' (G : GroupScheme (Spec (CommRingCat.of F)))
    (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X) :
    basePoints F K G x = GaloisPointComparison.baseChangeCoeffEquiv F K G x := by
  rw [basePoints_apply]
  apply Over.OverMorphism.ext
  rw [GaloisPointComparison.baseChangeCoeffEquiv_left, Lie.affineBaseChangeEquiv_left]
  change (𝟙 _ ≫ x.left) ≫ _ = _
  rw [Category.id_comp]

/-- Under `basePoints`, the transport of a `K`-point of `G_K` along `Spec σ` and the canonical
descent isomorphism is the Galois conjugate by `σ`. -/
theorem basePoints_descentBasePoint (G : GroupScheme (Spec (CommRingCat.of F)))
    (σ : K ≃ₐ[F] K)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X) :
    basePoints F K G (descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) G g) =
      GaloisPoint.conjugate F K G σ (basePoints F K G g) := by
  rw [basePoints_eq_baseChangeCoeffEquiv', basePoints_eq_baseChangeCoeffEquiv']
  apply Over.OverMorphism.ext
  rw [GaloisPointComparison.baseChangeCoeffEquiv_left]
  refine (descentBasePoint_fst (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) G g).trans ?_
  unfold GaloisPoint.conjugate
  rw [affinePointMap_apply]
  change _ = galoisBaseMap F K σ ≫ (GaloisPointComparison.baseChangeCoeffEquiv F K G g).left
  rw [GaloisPointComparison.baseChangeCoeffEquiv_left]

end Points

section Descent

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- Cancellation of a homomorphism of group schemes whose underlying morphism is a
monomorphism. -/
theorem cancel_mono_groupHom {S : Scheme.{u}} {A B C : GroupScheme S} {f f' : A ⟶ B}
    (i : B ⟶ C) [Mono i.hom.hom] (h : f ≫ i = f' ≫ i) : f = f' := by
  refine hom_ext_points fun V y => ?_
  have h' := congrArg (fun φ => y ≫ φ.hom.hom) h
  simp only [Grp.comp_hom_hom, ← Category.assoc] at h'
  exact (cancel_mono i.hom.hom).mp h'

/-- Conjugation by `g τ`, with `τ` a point of the torus `T`, restricts to `T` as conjugation by
`g`. -/
theorem inclusion_innerIso_mul {S : Scheme.{u}} {G : GroupScheme S} {T : CommGroupScheme S}
    (i : T.toGrp ⟶ G) (g : Over.mk (𝟙 S) ⟶ G.X) (τ : Over.mk (𝟙 S) ⟶ T.toGrp.X) :
    i ≫ (G.innerIso (g * (τ ≫ i.hom.hom))).hom = i ≫ (G.innerIso g).hom := by
  rw [innerIso_mul_hom, ← Category.assoc, ← innerIso_hom_comp,
    FiniteOrderStableTorusReduction.innerIso_hom_eq_id_of_comm T τ, Category.id_comp]

variable [IsSepClosure F K]

/-- Let `i : T → G` and `i' : T' → G` be maximal tori of a smooth affine group over `F`, `K` a
separable closure of `F` and `g` a `K`-point of `G_K` with image `x ∈ G(K)`. If
`i'(T'(K)) ⊆ x i(T(K)) x⁻¹` and, for every `σ ∈ Aut(K/F)`, the transport of `g` by `σ` is
`g i_K(τ)` for a point `τ` of `T_K`, then there is an isomorphism `φ : T ≅ T'` over `F` with
`i'_K ∘ φ_K = Int(g) ∘ i_K`. -/
theorem exists_iso_baseChange_comp_eq {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom] {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (i' : T'.toGrp ⟶ G) (hi' : IsMaximalTorus i')
    (g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X)
    (hle : ∀ p : affinePoints T'.toGrp (CommAlgCat.of F K),
      ∃ q : affinePoints T.toGrp (CommAlgCat.of F K),
        affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) p =
          basePoints F K G g * affinePointsTarget T.toGrp i (CommAlgCat.of F K) q *
            (basePoints F K G g)⁻¹)
    (hgal : ∀ σ : K ≃ₐ[F] K, ∃ τ : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp.X,
      descentBasePoint (algebraBaseMap F K) (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) G g =
        g * (τ ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map i).hom.hom)) :
    ∃ φ : T ≅ T',
      CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) ≫
          (GroupScheme.baseChange (algebraBaseMap F K)).map i' =
        (GroupScheme.baseChange (algebraBaseMap F K)).map i ≫
          (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have hrange := range_baseChange_eq_conj (K := K) i' hi' i hi (basePoints F K G g) hle
  rw [MulEquiv.symm_apply_apply] at hrange
  have hiK : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) :=
    (maximalTorusBaseChange F K G T i hi.1 hi.2.1).1 hi
  have hiK' : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T')
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i') :=
    (maximalTorusBaseChange F K G T' i' hi'.1 hi'.2.1).1 hi'
  have hc1 : IsClosedSubgroup ((GroupScheme.baseChange (algebraBaseMap F K)).map i ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom) :=
    hiK.2.1.comp_iso _
  have : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap F K)).map i ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom).hom.hom.left := hc1
  have : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap F K)).map i').hom.hom.left :=
    hiK'.2.1
  have hr1 : (SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map i')).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom) :=
    ⟨Over.mono_of_mono_left _, hrange.symm⟩
  have hr2 : (SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map i')).IsRepresentedBy
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i') :=
    ⟨Over.mono_of_mono_left _, rfl⟩
  let e := SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy hr1 hr2
  have he : e.hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map i' =
      (GroupScheme.baseChange (algebraBaseMap F K)).map i ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso g).hom :=
    SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp hr1 hr2
  have hcompat : ∀ σ : K ≃ₐ[F] K,
      (GroupScheme.baseChange (galoisBaseMap F K σ)).map e.hom ≫
          (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
            (galoisBaseMap_over F K σ) T'.toGrp).hom =
        (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) T.toGrp).hom ≫ e.hom := by
    intro σ
    have : Mono ((GroupScheme.baseChange (algebraBaseMap F K)).map i').hom.hom := hr2.1
    apply cancel_mono_groupHom ((GroupScheme.baseChange (algebraBaseMap F K)).map i')
    obtain ⟨τ, hτ⟩ := hgal σ
    rw [Category.assoc, ← descentBaseChangeIso_naturality, ← Category.assoc,
      ← Functor.map_comp, he, descent_conjugate_inclusion, descentBaseChangeIso_naturality,
      Category.assoc, Category.assoc, he, hτ]
    congr 1
    exact inclusion_innerIso_mul (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map i) g τ
  have : IsAffine T.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hi.1
  have : IsAffine T'.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hi'.1
  let φ₀ := Descent.GaloisHom.iso e.hom hcompat
  have hφ₀ : (GroupScheme.baseChange (algebraBaseMap F K)).map φ₀.hom = e.hom :=
    Descent.GaloisHom.baseChange_iso_hom e.hom hcompat
  refine ⟨⟨Additive.ofMul φ₀.hom, Additive.ofMul φ₀.inv, congrArg Additive.ofMul φ₀.hom_inv_id,
    congrArg Additive.ofMul φ₀.inv_hom_id⟩, ?_⟩
  change (GroupScheme.baseChange (algebraBaseMap F K)).map φ₀.hom ≫ _ = _
  rw [hφ₀, he]

omit [IsSepClosure F K] in
/-- `basePoints` turns the base change of a homomorphism of commutative group schemes into the
homomorphism on `K`-points. -/
theorem basePoints_comp_baseChange_groupHom {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : T ⟶ T')
    (t : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj T.toGrp).X) :
    basePoints F K T'.toGrp (t ≫ (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f)).hom.hom) =
      affinePointsTarget T.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F K)
        (basePoints F K T.toGrp t) :=
  basePoints_comp_baseChange (CommGroupScheme.groupHom f) t

/-- Let `i : T → G` and `i' : T' → G` be maximal tori of a smooth affine group over `F`, `K` a
separable closure of `F` and `x ∈ G(K)`. If `i'(T'(K)) ⊆ x i(T(K)) x⁻¹` and
`x⁻¹ σ(x) ∈ i(T(K))` for every `σ ∈ Aut(K/F)`, then there is an isomorphism `φ : T ≅ T'` over
`F` with `i'(φ(t)) = x i(t) x⁻¹` for every `t ∈ T(K)`. -/
theorem exists_iso_of_conj {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom] {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (i' : T'.toGrp ⟶ G) (hi' : IsMaximalTorus i')
    (x : affinePoints G (CommAlgCat.of F K))
    (hle : ∀ p : affinePoints T'.toGrp (CommAlgCat.of F K),
      ∃ q : affinePoints T.toGrp (CommAlgCat.of F K),
        affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) p =
          x * affinePointsTarget T.toGrp i (CommAlgCat.of F K) q * x⁻¹)
    (hgal : ∀ σ : K ≃ₐ[F] K, x⁻¹ * GaloisPoint.conjugate F K G σ x ∈
      (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range) :
    ∃ φ : T ≅ T', ∀ t : affinePoints T.toGrp (CommAlgCat.of F K),
      affinePointsTarget T'.toGrp i' (CommAlgCat.of F K)
          (affinePointsTarget T.toGrp (CommGroupScheme.groupHom φ.hom) (CommAlgCat.of F K) t) =
        x * affinePointsTarget T.toGrp i (CommAlgCat.of F K) t * x⁻¹ := by
  obtain ⟨φ, hφ⟩ := exists_iso_baseChange_comp_eq (K := K) i hi i' hi'
    ((basePoints F K G).symm x)
    (by simpa only [MulEquiv.apply_symm_apply] using hle) (by
      intro σ
      obtain ⟨τ₀, hτ₀⟩ := MonoidHom.mem_range.mp (hgal σ)
      refine ⟨(basePoints F K T.toGrp).symm τ₀, ?_⟩
      apply (basePoints F K G).injective
      rw [basePoints_descentBasePoint, map_mul, basePoints_comp_baseChange,
        MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hτ₀, mul_inv_cancel_left])
  refine ⟨φ, fun t => ?_⟩
  have h1 : basePoints F K G ((basePoints F K T.toGrp).symm t ≫
      (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map i').hom.hom) =
      basePoints F K G ((basePoints F K T.toGrp).symm t ≫
        ((GroupScheme.baseChange (algebraBaseMap F K)).map i ≫
          (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
            ((basePoints F K G).symm x)).hom).hom.hom) := by
    rw [hφ]
  rw [basePoints_comp_baseChange_innerIso, MulEquiv.apply_symm_apply] at h1
  rw [← h1, Grp.comp_hom_hom, ← Category.assoc, basePoints_comp_baseChange,
    basePoints_comp_baseChange_groupHom, MulEquiv.apply_symm_apply]

/-- Let `i : T → G` and `i' : T' → G` be maximal tori of a smooth affine group over `F` and `K` a
separable closure of `F`. If `i'(T'(K)) ⊆ i(T(K))`, then `i' ∘ φ = i` for an isomorphism
`φ : T ≅ T'` over `F`. -/
theorem exists_iso_comp_eq_of_le {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [Smooth G.X.hom] {T T' : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (i' : T'.toGrp ⟶ G) (hi' : IsMaximalTorus i')
    (hle : ∀ p : affinePoints T'.toGrp (CommAlgCat.of F K),
      ∃ q : affinePoints T.toGrp (CommAlgCat.of F K),
        affinePointsTarget T'.toGrp i' (CommAlgCat.of F K) p =
          affinePointsTarget T.toGrp i (CommAlgCat.of F K) q) :
    ∃ φ : T ≅ T', CommGroupScheme.groupHom φ.hom ≫ i' = i := by
  obtain ⟨φ, hφ⟩ := exists_iso_baseChange_comp_eq (K := K) i hi i' hi' 1
    (by
      intro p
      obtain ⟨q, hq⟩ := hle p
      exact ⟨q, by rw [map_one, one_mul, inv_one, mul_one, hq]⟩)
    (by
      intro σ
      refine ⟨1, ?_⟩
      apply (basePoints F K G).injective
      simp only [basePoints_descentBasePoint, map_mul, basePoints_comp_baseChange, map_one,
        mul_one])
  refine ⟨φ, ?_⟩
  let := GaloisCocharacterDescent.faithful_algebraPullback F K
  apply (GroupScheme.baseChange (algebraBaseMap F K)).map_injective
  rw [Functor.map_comp]
  change CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map φ.hom) ≫
    _ = _
  rw [hφ, innerIso_one_hom, Category.comp_id]

end Descent

end Langlands.Endoscopy.TransferFactor
