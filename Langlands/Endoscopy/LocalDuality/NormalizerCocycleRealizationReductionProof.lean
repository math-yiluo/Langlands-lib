import Langlands.Endoscopy.LocalDuality.NormalizerCocycleRealizationReduction
import Langlands.Endoscopy.LocalDuality.FiniteRecoveryProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.Rational.TorusConjugatorGaloisCocycle
import Langlands.GroupScheme.Descent.GaloisInvariantClosedSubgroups
import Langlands.GroupScheme.Torus.MaximalDescent
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Rational.DynamicReflectionCell
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.NormalizerRepresentability
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.CocharacterTransportNaturality
import Langlands.GroupScheme.Rational.UnipotentRadicalGalois
import Langlands.GroupScheme.Rational.NormalizerGaloisAction
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Proof of the reduction of the realization of normalizer cocycles -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

namespace NormalizerCocycleRealizationReductionProof

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
  GroupScheme.AlgebraicFundamentalGroup GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

universe u

section Ranges

variable {S : Scheme.{u}}

/-- Postcomposing two homomorphisms with equal ranges with the same isomorphism keeps the
ranges equal. -/
theorem range_comp_iso_eq {H H' G G' : GroupScheme S} {i : H ⟶ G} {i' : H' ⟶ G}
    (h : SubgroupFunctor.range i = SubgroupFunctor.range i') (e : G ≅ G') :
    SubgroupFunctor.range (i ≫ e.hom) = SubgroupFunctor.range (i' ≫ e.hom) := by
  have key : ∀ {H₁ H₂ : GroupScheme S} {i₁ : H₁ ⟶ G} {i₂ : H₂ ⟶ G},
      SubgroupFunctor.range i₁ = SubgroupFunctor.range i₂ →
        SubgroupFunctor.range (i₁ ≫ e.hom) ≤ SubgroupFunctor.range (i₂ ≫ e.hom) := by
    intro H₁ H₂ i₁ i₂ h T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ i₁.hom.hom ∈ (SubgroupFunctor.range i₂).carrier T := by
      rw [← h]
      exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp hy
    refine SubgroupFunctor.mem_range.mpr ⟨z, ?_⟩
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc, hz]
  exact le_antisymm (key h) (key h.symm)

/-- If `m` normalizes a homomorphism `j` from a commutative group scheme, and the centralizer
of `j` is the range of `i`, then conjugation by `m` preserves the range of `i`. -/
theorem range_comp_innerIso_eq_of_normalizing {U T : CommGroupScheme S} {H : GroupScheme S}
    {j : U.toGrp ⟶ H} {i : T.toGrp ⟶ H} {m : Over.mk (𝟙 S) ⟶ H.X} {θ : U ≅ U}
    (hm : IsNormalizingPoint j m θ) (hc : torusCentralizer j = SubgroupFunctor.range i) :
    SubgroupFunctor.range (i ≫ (H.innerIso m).hom) = SubgroupFunctor.range i := by
  let θg : U.toGrp ≅ U.toGrp :=
    { hom := CommGroupScheme.groupHom θ.hom
      inv := CommGroupScheme.groupHom θ.inv
      hom_inv_id := congrArg Additive.toMul θ.hom_inv_id
      inv_hom_id := congrArg Additive.toMul θ.inv_hom_id }
  have hθ : SubgroupFunctor.range (CommGroupScheme.groupHom θ.hom ≫ j) =
      SubgroupFunctor.range j :=
    SubgroupFunctor.range_iso_comp θg j
  have key : SubgroupFunctor.range i =
      (SubgroupFunctor.range i).comap (H.innerIso m).hom := by
    have h1 := SubgroupFunctor.centralizer_range_eq_comap_of_iso j (H.innerIso m)
    have hm' : j ≫ (H.innerIso m).hom = CommGroupScheme.groupHom θ.hom ≫ j := hm
    rw [hm', hθ, ← torusCentralizer_eq_centralizer_range, hc] at h1
    exact h1
  have hmem : ∀ {V : Over S} (z : V ⟶ H.X), z ∈ (SubgroupFunctor.range i).carrier V ↔
      z ≫ (H.innerIso m).hom.hom.hom ∈ (SubgroupFunctor.range i).carrier V := by
    intro V z
    conv_lhs => rw [key]
    exact SubgroupFunctor.mem_comap
  apply le_antisymm
  · intro V x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have hy : y ≫ i.hom.hom ∈ (SubgroupFunctor.range i).carrier V :=
      SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    rw [hmem] at hy
    simpa only [Grp.comp_hom_hom, Category.assoc] using hy
  · intro V x hx
    have hz : x ≫ (H.innerIso m).inv.hom.hom ∈ (SubgroupFunctor.range i).carrier V := by
      rw [hmem, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom,
        Category.comp_id]
      exact hx
    obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hz
    refine SubgroupFunctor.mem_range.mpr ⟨y, ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, hy, Category.assoc, ← Grp.comp_hom_hom,
      Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

end Ranges

section Galois

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section Descent

variable {B S : Scheme.{u}} (b : S ⟶ B) (a : S ⟶ S) (ha : a ≫ b = b)

/-- Base change of a conjugate `j ≫ int(h)`. -/
theorem baseChange_map_comp_innerIso {H G : GroupScheme S} (j : H ⟶ G)
    (h : Over.mk (𝟙 S) ⟶ G.X) :
    (GroupScheme.baseChange a).map (j ≫ (G.innerIso h).hom) =
      (GroupScheme.baseChange a).map j ≫
        (((GroupScheme.baseChange a).obj G).innerIso (baseChangeBasePoint a G h)).hom := by
  rw [Functor.map_comp, baseChange_innerIso_hom]

/-- The descent isomorphism intertwines inner automorphisms. -/
theorem innerIso_comp_descent {G : GroupScheme B}
    (p : Over.mk (𝟙 S) ⟶
      ((GroupScheme.baseChange a).obj ((GroupScheme.baseChange b).obj G)).X) :
    (((GroupScheme.baseChange a).obj ((GroupScheme.baseChange b).obj G)).innerIso p).hom ≫
      (descentBaseChangeIso b a ha G).hom =
      (descentBaseChangeIso b a ha G).hom ≫
        (((GroupScheme.baseChange b).obj G).innerIso
          (p ≫ (descentBaseChangeIso b a ha G).hom.hom.hom)).hom :=
  innerIso_hom_comp _ _

/-- Descent transport of a conjugate `i_S ≫ int(h)` of a base-changed homomorphism. -/
theorem baseChange_descent_comp_innerIso {H G : GroupScheme B} (i : H ⟶ G)
    (h : Over.mk (𝟙 S) ⟶ ((GroupScheme.baseChange b).obj G).X) :
    (GroupScheme.baseChange a).map ((GroupScheme.baseChange b).map i ≫
        (((GroupScheme.baseChange b).obj G).innerIso h).hom) ≫
      (descentBaseChangeIso b a ha G).hom =
      (descentBaseChangeIso b a ha H).hom ≫ (GroupScheme.baseChange b).map i ≫
        (((GroupScheme.baseChange b).obj G).innerIso
          (baseChangeBasePoint a ((GroupScheme.baseChange b).obj G) h ≫
            (descentBaseChangeIso b a ha G).hom.hom.hom)).hom := by
  rw [baseChange_map_comp_innerIso, Category.assoc, innerIso_comp_descent,
    ← Category.assoc, descentBaseChangeIso_naturality, Category.assoc]

/-- `baseChange_descent_comp_innerIso` with the transported point named by an equation, so that
it applies to any spelling of that point. -/
theorem baseChange_descent_comp_innerIso_of_eq {H G : GroupScheme B} (i : H ⟶ G)
    (h z : Over.mk (𝟙 S) ⟶ ((GroupScheme.baseChange b).obj G).X)
    (hz : z = baseChangeBasePoint a ((GroupScheme.baseChange b).obj G) h ≫
      (descentBaseChangeIso b a ha G).hom.hom.hom) :
    (GroupScheme.baseChange a).map ((GroupScheme.baseChange b).map i ≫
        (((GroupScheme.baseChange b).obj G).innerIso h).hom) ≫
      (descentBaseChangeIso b a ha G).hom =
      (descentBaseChangeIso b a ha H).hom ≫ (GroupScheme.baseChange b).map i ≫
        (((GroupScheme.baseChange b).obj G).innerIso z).hom := by
  subst hz
  exact baseChange_descent_comp_innerIso b a ha i h

end Descent

/-- The Galois translate of a conjugate `i_K ≫ int(h)` is the descent isomorphism followed by
`i_K ≫ int(σ h)`. -/
theorem radicalGaloisHom_comp_innerIso {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)
    (h : rationalPoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
    (σ : K ≃ₐ[k] K) :
    radicalGaloisHom ((GroupScheme.baseChange (algebraBaseMap k K)).map i ≫
        (((GroupScheme.baseChange (algebraBaseMap k K)).obj G).innerIso h).hom) σ =
      (descentBaseChangeIso (algebraBaseMap k K) (galoisBaseMap k K σ)
          (galoisBaseMap_over k K σ) T.toGrp).hom ≫
        (GroupScheme.baseChange (algebraBaseMap k K)).map i ≫
          (((GroupScheme.baseChange (algebraBaseMap k K)).obj G).innerIso
            (rationalConjugate k K G σ h)).hom :=
  baseChange_descent_comp_innerIso_of_eq (algebraBaseMap k K) (galoisBaseMap k K σ)
    (galoisBaseMap_over k K σ) i h _ (rationalConjugate_eq_baseChange_descent k K σ h)

/-- If `σ(x) = x * y` and conjugation by `y` preserves the range of `i_K`, then the range of
`i_K ≫ int(x)` is invariant under the Galois translate. -/
theorem range_radicalGaloisHom_comp_innerIso_eq {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)
    (x : rationalPoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
    (σ : K ≃ₐ[k] K) (y : rationalPoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
    (hx : rationalConjugate k K G σ x = x * y)
    (hy : SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap k K)).map i ≫
        (((GroupScheme.baseChange (algebraBaseMap k K)).obj G).innerIso y).hom) =
      SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap k K)).map i)) :
    SubgroupFunctor.range (radicalGaloisHom ((GroupScheme.baseChange (algebraBaseMap k K)).map i ≫
        (((GroupScheme.baseChange (algebraBaseMap k K)).obj G).innerIso x).hom) σ) =
      SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap k K)).map i ≫
        (((GroupScheme.baseChange (algebraBaseMap k K)).obj G).innerIso x).hom) := by
  rw [radicalGaloisHom_comp_innerIso, hx, innerIso_mul_hom, SubgroupFunctor.range_iso_comp,
    ← Category.assoc]
  exact range_comp_iso_eq hy _

/-- Galois conjugation of `K`-points commutes with base-changed homomorphisms. -/
theorem rationalConjugate_map_baseChange {G H : GroupScheme (Spec (CommRingCat.of k))}
    (f : G ⟶ H) (σ : K ≃ₐ[k] K) (s : rationalPoints (baseChanged k K G)) :
    rationalConjugate k K H σ
        (rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap k K)).map f) s) =
      rationalPoints.map ((GroupScheme.baseChange (algebraBaseMap k K)).map f)
        (rationalConjugate k K G σ s) := by
  apply (baseChangeCoeffEquiv k K H).injective
  rw [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_map,
    baseChangeCoeffEquiv_map, baseChangeCoeffEquiv_rationalConjugate]
  exact DFunLike.congr_fun
    (G.affinePointsTarget_naturality f (CommAlgCat.ofHom σ.toAlgHom))
    (baseChangeCoeffEquiv k K G s)

/-- If `σ(g) = g * m` for `K`-points of `C`, then the same holds for their images under a
base-changed homomorphism `f`. -/
theorem rationalConjugate_comp_eq_mul {C G : GroupScheme (Spec (CommRingCat.of k))}
    (f : C ⟶ G) (σ : K ≃ₐ[k] K)
    (g m : rationalPoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj C))
    (hg : rationalConjugate k K C σ g = g * m) :
    rationalConjugate k K G σ (g ≫ ((GroupScheme.baseChange (algebraBaseMap k K)).map f).hom.hom :
        rationalPoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj G)) =
      (g ≫ ((GroupScheme.baseChange (algebraBaseMap k K)).map f).hom.hom :
          rationalPoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj G)) *
        (m ≫ ((GroupScheme.baseChange (algebraBaseMap k K)).map f).hom.hom :
          rationalPoints ((GroupScheme.baseChange (algebraBaseMap k K)).obj G)) := by
  have h := rationalConjugate_map_baseChange f σ g
  rw [hg, map_mul] at h
  exact h

/-- Galois transport of cocharacters intertwines postcomposition with an isomorphism `e` and
with its descent transport. -/
theorem galoisRepresentation_comp_hom {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
    (e : (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T') (σ : K ≃ₐ[k] K)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)) :
    cocharacterLattice.galoisRepresentation k K T' σ (ν ≫ e.hom) =
      cocharacterLattice.galoisRepresentation k K T σ ν ≫
        ((CommGroupScheme.descentBaseChangeIso _ _ (galoisBaseMap_over k K σ) T).symm ≪≫
          (CommGroupScheme.baseChange (galoisBaseMap k K σ)).mapIso e ≪≫
            CommGroupScheme.descentBaseChangeIso _ _ (galoisBaseMap_over k K σ) T').hom := by
  have hα := galoisBaseMap_over k K σ
  apply Additive.toMul.injective
  change transportCocharacter _ _ hα T'.toGrp
      (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom e.hom) =
    transportCocharacter _ _ hα T.toGrp (CommGroupScheme.groupHom ν) ≫
      ((descentBaseChangeIso _ _ hα T.toGrp).inv ≫
        (GroupScheme.baseChange (galoisBaseMap k K σ)).map (CommGroupScheme.groupHom e.hom) ≫
          (descentBaseChangeIso _ _ hα T'.toGrp).hom)
  simp only [transportCocharacter, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

end Galois

section Cancel

variable {S : Scheme.{u}}

/-- Homomorphisms agreeing after a closed subgroup inclusion are equal. -/
theorem eq_of_comp_eq_of_isClosedSubgroup {H H' G : GroupScheme S} {i : H ⟶ G}
    (hi : IsClosedSubgroup i) {f f' : H' ⟶ H} (h : f ≫ i = f' ≫ i) : f = f' := by
  have := hi.mono_overHom
  refine hom_ext_points fun U x => (cancel_mono i.hom.hom).mp ?_
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]

/-- An isomorphism of the underlying group schemes of two commutative group schemes. -/
def commIsoOfGrpIso {A B : CommGroupScheme S} (E : A.toGrp ≅ B.toGrp) : A ≅ B where
  hom := Additive.ofMul E.hom
  inv := Additive.ofMul E.inv
  hom_inv_id := congrArg Additive.ofMul E.hom_inv_id
  inv_hom_id := congrArg Additive.ofMul E.inv_hom_id

end Cancel

/-- A locally constant normalized cocycle `n` in the `K`-points of a simply connected group over
a nonarchimedean local field is `n σ = g⁻¹ σ(g)` for some `K`-point `g`. -/
theorem exists_rationalConjugate_eq_mul (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (K : Type u) [Field K] [Algebra F K]
    [IsGalois F K] (C : GroupScheme (Spec (CommRingCat.of F))) (hC : IsSimplyConnected C)
    (n : (K ≃ₐ[F] K) → rationalPoints (baseChanged F K C)) (hn : IsLocallyConstant n)
    (hcoc : ∀ σ τ : K ≃ₐ[F] K, n (σ * τ) = n σ * rationalConjugate F K C σ (n τ)) :
    ∃ g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj C),
      ∀ σ : K ≃ₐ[F] K, rationalConjugate F K C σ g = g * n σ := by
  have : IsAffineHom C.X.hom := hC.isSemisimple.isConnectedReductive.isAffineHom
  let c : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (C.affinePoints (CommAlgCat.of F K)) :=
    ⟨fun σ => baseChangeCoeffEquiv F K C (n σ), fun σ τ => by
      change baseChangeCoeffEquiv F K C (n (σ * τ)) = baseChangeCoeffEquiv F K C (n σ) *
        GaloisPoint.conjugate F K C σ (baseChangeCoeffEquiv F K C (n τ))
      rw [hcoc, map_mul, baseChangeCoeffEquiv_rationalConjugate]⟩
  have hc : IsLocallyConstant c.val :=
    show IsLocallyConstant (fun σ => baseChangeCoeffEquiv F K C (n σ)) from
      hn.comp (baseChangeCoeffEquiv F K C)
  obtain ⟨y, hy⟩ := Quotient.exact (simplyConnectedH1 F K C hC c hc)
  refine ⟨(baseChangeCoeffEquiv F K C).symm y⁻¹, fun σ => (baseChangeCoeffEquiv F K C).injective ?_⟩
  rw [baseChangeCoeffEquiv_rationalConjugate, map_mul, MulEquiv.apply_symm_apply, map_inv]
  have h1 : (1 : C.affinePoints (CommAlgCat.of F K)) =
      y⁻¹ * baseChangeCoeffEquiv F K C (n σ) * GaloisPoint.conjugate F K C σ y := hy σ
  exact (eq_inv_of_mul_eq_one_left h1.symm).symm

section Realization

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Conjugation by the image of a `K`-point normalizing the preimage torus preserves the range
of the base-changed maximal torus. -/
theorem range_inclusion_comp_innerIso_eq (hptc : PreimageTorusCentralizerStatement.{u})
    (hG : IsConnectedReductive G) (a : Choice F G)
    {m : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.cover)}
    {θ : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus}
    (hm : IsNormalizingPoint (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.scInclusion) m θ) :
    SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          (m ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map
            (a.covering ≫ a.derivedInclusion)).hom.hom)).hom) =
      SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) := by
  refine range_comp_innerIso_eq_of_normalizing
    (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus) (hm.comp_hom _) ?_
  rw [← Functor.map_comp, torusCentralizer_baseChange, hptc F G hG a, ← SubgroupFunctor.range_baseChangeHom]

/-- Conjugating the maximal torus by the image of `g` and descending, the preimage tori are
conjugate by `g` itself. -/
theorem exists_scTorus_iso (a : Choice F G) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : T₀.toGrp ⟶ G) (hj : IsMaximalTorus j)
    (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.cover))
    (e : (GroupScheme.baseChange (algebraBaseMap F K)).obj T₀.toGrp ≅
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus).toGrp)
    (he : (GroupScheme.baseChange (algebraBaseMap F K)).map j =
      e.hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          (g ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map
            (a.covering ≫ a.derivedInclusion)).hom.hom)).hom) :
    ∃ eU : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus ≅
        (CommGroupScheme.baseChange (algebraBaseMap F K)).obj
          ({ a with torus := T₀, inclusion := j, isMaximal := hj } : Choice F G).scTorus,
      StarActionIndependence.IsConjugatingPoint
        (C := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus)
        (C' := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj
          ({ a with torus := T₀, inclusion := j, isMaximal := hj } : Choice F G).scTorus)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map a.scInclusion)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map
          ({ a with torus := T₀, inclusion := j, isMaximal := hj } : Choice F G).scInclusion)
        g eU := by
  let pK := (GroupScheme.baseChange (algebraBaseMap F K)).map (a.covering ≫ a.derivedInclusion)
  have eq₂ : (GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion ≫
      (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso (g ≫ pK.hom.hom)).hom =
      e.inv ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map j := by
    rw [he, Iso.inv_hom_id_assoc]
  let E₂ := pullback.map pK ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion)
    pK ((GroupScheme.baseChange (algebraBaseMap F K)).map j)
    (((GroupScheme.baseChange (algebraBaseMap F K)).obj a.cover).innerIso g).hom e.inv
    (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso (g ≫ pK.hom.hom)).hom
    (innerIso_hom_comp pK g).symm eq₂
  have hE₂ : IsIso E₂ := by dsimp only [E₂]; infer_instance
  let E := subgroupIntersectionBaseChangeIso (algebraBaseMap F K)
      (a.covering ≫ a.derivedInclusion) a.inclusion ≪≫ asIso E₂ ≪≫
    (subgroupIntersectionBaseChangeIso (algebraBaseMap F K)
      (a.covering ≫ a.derivedInclusion) j).symm
  refine ⟨commIsoOfGrpIso E, ?_⟩
  change _ ≫ _ = E.hom ≫ _
  simp only [E, E₂, pK, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, pullback.map,
    subgroupIntersectionBaseChangeIso, Choice.scInclusion, subgroupIntersectionFst,
    PreservesPullback.iso_inv_fst, pullback.lift_fst, PreservesPullback.iso_hom_fst_assoc]

/-- If `g` conjugates the preimage torus of `a` to that of `b` through `eU`, `m` normalizes the
preimage torus of `a` through `θ`, and `σ(g) = g * m`, then the Galois translate of `eU` is
`θ` followed by `eU`. -/
theorem descent_scTorus_iso_eq (a : Choice F G) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : T₀.toGrp ⟶ G) (hj : IsMaximalTorus j)
    {eU : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj
        ({ a with torus := T₀, inclusion := j, isMaximal := hj } : Choice F G).scTorus}
    {g m : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj a.cover)}
    {θ : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus}
    (σ : K ≃ₐ[F] K)
    (hm : IsNormalizingPoint (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.scInclusion) m θ)
    (heU : StarActionIndependence.IsConjugatingPoint
        (C := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus)
        (C' := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj
          ({ a with torus := T₀, inclusion := j, isMaximal := hj } : Choice F G).scTorus)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map a.scInclusion)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map
          ({ a with torus := T₀, inclusion := j, isMaximal := hj } : Choice F G).scInclusion)
        g eU)
    (hg : rationalConjugate F K a.cover σ g = g * m) :
    (CommGroupScheme.descentBaseChangeIso _ _ (galoisBaseMap_over F K σ) a.scTorus).symm ≪≫
        (CommGroupScheme.baseChange (galoisBaseMap F K σ)).mapIso eU ≪≫
          CommGroupScheme.descentBaseChangeIso _ _ (galoisBaseMap_over F K σ)
            ({ a with torus := T₀, inclusion := j, isMaximal := hj } : Choice F G).scTorus =
        θ ≪≫ eU := by
  have hclosed : IsClosedSubgroup ((GroupScheme.baseChange (algebraBaseMap F K)).map
      ({ a with torus := T₀, inclusion := j, isMaximal := hj } : Choice F G).scInclusion) :=
    IsClosedSubgroup.baseChange (algebraBaseMap F K)
      (Choice.scInclusion_isMaximalTorus ({ a with torus := T₀, inclusion := j, isMaximal := hj } :
        Choice F G)).2.1
  have h1 := heU.baseChange_descent_of_eq (algebraBaseMap F K) (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) a.scInclusion
      ({ a with torus := T₀, inclusion := j, isMaximal := hj } : Choice F G).scInclusion
      (hg.symm.trans (rationalConjugate_eq_baseChange_descent F K σ g))
  have h2 := StarActionIndependence.IsConjugatingPoint.mul hm heU
  apply Iso.ext
  apply Additive.toMul.injective
  exact eq_of_comp_eq_of_isClosedSubgroup hclosed (Eq.trans (Eq.symm h1) h2)

end Realization

/-- **Reduction.** The centralizer of the preimage torus implies the realization of normalizer
cocycles of the simply connected preimage torus by maximal tori. -/
theorem normalizerCocycleRealizationReduction :
    NormalizerCocycleRealizationReductionStatement.{u} := by
  intro hptc F K _ _ _ _ _ _ _ G hG a n θ hn hcoc hnorm
  have hsc : IsSimplyConnected a.cover := a.isCover.isSimplyConnectedCover.isSimplyConnected
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  obtain ⟨g, hg⟩ := exists_rationalConjugate_eq_mul F K a.cover hsc n hn hcoc
  obtain ⟨x, hxg⟩ : ∃ x : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G),
      x = (g ≫ ((GroupScheme.baseChange (algebraBaseMap F K)).map
        (a.covering ≫ a.derivedInclusion)).hom.hom :
          rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj G)) := ⟨_, rfl⟩
  have hx := fun σ : K ≃ₐ[F] K =>
    rationalConjugate_comp_eq_mul (a.covering ≫ a.derivedInclusion) σ g (n σ) (hg σ)
  rw [← hxg] at hx
  have hinv : ∀ σ : K ≃ₐ[F] K, SubgroupFunctor.range (radicalGaloisHom
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso x).hom) σ) =
      SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso x).hom) :=
    fun σ => range_radicalGaloisHom_comp_innerIso_eq a.inclusion x σ _ (hx σ)
      (range_inclusion_comp_innerIso_eq hptc hG a (hnorm σ))
  have hmax : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso x).hom) :=
    ((maximalTorusBaseChange F K G a.torus a.inclusion a.isMaximal.1 a.isMaximal.2.1).mp
      a.isMaximal).comp_iso _
  obtain ⟨T₀, j, e, hj, -, hje⟩ := hmax.exists_descent_of_overlap_range_eq
    (Descent.GaloisInvariantClosedSubgroup.overlap_range_eq hmax.2.1 hinv)
  obtain ⟨eU, heU⟩ := exists_scTorus_iso a j hj g e (by rw [hje, hxg])
  let b : Choice F G := { a with torus := T₀, inclusion := j, isMaximal := hj }
  have hgal := fun σ => descent_scTorus_iso_eq a j hj σ (hnorm σ) heU (hg σ)
  let eL : a.scLattice K ≃+ b.scLattice K :=
    { toFun := fun ν => ν ≫ eU.hom
      invFun := fun ν => ν ≫ eU.inv
      left_inv := fun ν => by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      right_inv := fun ν => by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      map_add' := fun ν ν' => Preadditive.add_comp _ _ _ ν ν' _ }
  refine ⟨b, eL.toIntLinearEquiv, fun σ ν => ?_⟩
  change (cocharacterLattice.galoisRepresentation F K a.scTorus σ ν ≫ (θ σ).hom) ≫ eU.hom =
    cocharacterLattice.galoisRepresentation F K b.scTorus σ (ν ≫ eU.hom)
  rw [galoisRepresentation_comp_hom, hgal σ, Iso.trans_hom, Category.assoc]

end NormalizerCocycleRealizationReductionProof

end Langlands.Endoscopy.LocalDuality
