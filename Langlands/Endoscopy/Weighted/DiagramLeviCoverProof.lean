import Langlands.Endoscopy.Weighted.DiagramLeviCover
import Langlands.Endoscopy.Weighted.DiagramLieCoverClass
import Langlands.Endoscopy.Weighted.DiagramLieCoverLift
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # The Lie algebra of a Levi in an ambient simply connected cover: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Opposite
open Nonstandard CentralProjection
open scoped _root_.CategoryTheory.MonObj TensorProduct

namespace DiagramLeviCoverProof

open StableToralClassProof DiagramLieCoverTorus DiagramLieCoverClass

/-- An action through an injective equivariant linear map exists and is unique as soon as
the image is stable. -/
theorem existsUnique_action {E M V Γ : Type} [Field E] [AddCommGroup M] [Module E M]
    [AddCommGroup V] [Module E V] [Monoid Γ] (φ : M →ₗ[E] V) (hφ : Function.Injective φ)
    (A : Γ →* Module.End E V) (hst : ∀ g x, ∃ y, φ y = A g (φ x)) :
    ∃! ρ : Γ →* Module.End E M, ∀ g x, φ (ρ g x) = A g (φ x) := by
  choose r hr using hst
  let ρ₀ : Γ → Module.End E M := fun g =>
    { toFun := r g
      map_add' := fun x y => hφ (by rw [map_add, hr, hr, hr, map_add, map_add])
      map_smul' := fun c x => hφ (by rw [map_smul, hr, hr, map_smul, map_smul]; rfl) }
  have h0 : ∀ g x, φ (ρ₀ g x) = A g (φ x) := hr
  refine ⟨{ toFun := ρ₀, map_one' := ?_, map_mul' := ?_ }, h0, ?_⟩
  · ext x
    apply hφ
    rw [h0, map_one]
    rfl
  · intro g h
    ext x
    apply hφ
    rw [h0, map_mul, Module.End.mul_apply, Module.End.mul_apply, h0, h0]
  · intro ρ hρ
    ext g x
    apply hφ
    rw [hρ]
    exact (h0 g x).symm

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem targetMapLinear_comp {H₁ H₂ H₃ : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H₁.X.hom] [IsAffineHom H₂.X.hom] [IsAffineHom H₃.X.hom]
    (u : H₁ ⟶ H₂) (v : H₂ ⟶ H₃) (E : Type) [CommRing E] [Algebra F E]
    (X : Additive (lieKernel H₁ E)) :
    Lie.targetMapLinear (u ≫ v) E X = Lie.targetMapLinear v E (Lie.targetMapLinear u E X) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change X.toMul.val ≫ (u ≫ v).hom.hom = (X.toMul.val ≫ u.hom.hom) ≫ v.hom.hom
  rw [Grp.comp_hom_hom, Category.assoc]

/-- A homomorphism whose composite with a closed inclusion factors through a map with
injective differential has injective differential. -/
theorem injective_of_square {P N C G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom P.X.hom] [IsAffineHom N.X.hom] [IsAffineHom C.X.hom] [IsAffineHom G.X.hom]
    {f : P ⟶ N} {i : N ⟶ G} {j : P ⟶ C} {q : C ⟶ G} (hsq : j ≫ q = f ≫ i)
    [Mono j.hom.hom] (E : Type) [CommRing E] [Algebra F E]
    (hq : Function.Injective (Lie.targetMapLinear q E)) :
    Function.Injective (Lie.targetMapLinear f E) := by
  intro X Y h
  apply Lie.targetMapLinear_injective j E
  apply hq
  rw [← targetMapLinear_comp, ← targetMapLinear_comp, hsq, targetMapLinear_comp,
    targetMapLinear_comp, h]

/-- A point whose image is central in the ambient group acts trivially on the Lie algebra. -/
theorem adjoint_eq_self_of_central {N G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom N.X.hom] [IsAffineHom G.X.hom] (i : N ⟶ G) [Mono i.hom.hom]
    (c : Lie.AffinePoints N K)
    (hc : c ≫ i.hom.hom ∈ (center G).carrier
      ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of (CommRingCat.of F) K))))
    (W : Additive (lieKernel N K)) : adjoint N K c W = W := by
  apply Lie.targetMapLinear_injective i K
  rw [← adjoint_target, Lie.adjoint_eq_self_of_mem_scheme_center G _ hc]

/-- Over an algebraically closed field each point of the Levi is the product of a point with
central image in the ambient group and the image of a point of its preimage in the cover. -/
theorem exists_lift [IsAlgClosed K] {P N G D C : GroupScheme (Spec (CommRingCat.of F))}
    {d : D ⟶ G} {π : C ⟶ D} {A : CommGroupScheme (Spec (CommRingCat.of F))}
    {a : A.toGrp ⟶ G} {i : N ⟶ G} {j : P ⟶ C} {f : P ⟶ N}
    (h : IsSimplyConnectedDerivedCover d π) (hi : (torusCentralizer a).IsRepresentedBy i)
    (hsq : j ≫ π ≫ d = f ≫ i)
    (hrange : SubgroupFunctor.range j = (SubgroupFunctor.range i).comap (π ≫ d))
    (g : Lie.AffinePoints N K) :
    ∃ a' : Lie.AffinePoints P K, ∃ c : Lie.AffinePoints N K,
      c ≫ i.hom.hom ∈ (center G).carrier
        ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of (CommRingCat.of F) K))) ∧
      g = c * (a' ≫ f.hom.hom) := by
  have : Mono i.hom.hom := hi.1
  obtain ⟨a₀, c₀, hc₀, hg⟩ := h.exists_central_mul_lift (K := K) (g ≫ i.hom.hom)
  have hc₀' : c₀ ∈ (torusCentralizer a).carrier _ := fun V b t => hc₀ V b (t ≫ a.hom.hom)
  rw [← hi.2] at hc₀'
  obtain ⟨c, rfl⟩ := SubgroupFunctor.mem_range.mp hc₀'
  have ha₀ : a₀ ∈ (SubgroupFunctor.range j).carrier _ := by
    rw [hrange, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range]
    refine ⟨c⁻¹ * g, ?_⟩
    rw [MonObj.mul_comp, GrpObj.inv_comp, hg, inv_mul_cancel_left]
  obtain ⟨a', rfl⟩ := SubgroupFunctor.mem_range.mp ha₀
  refine ⟨a', c, hc₀, ?_⟩
  apply (cancel_mono i.hom.hom).mp
  have hsq' : j.hom.hom ≫ (π ≫ d).hom.hom = f.hom.hom ≫ i.hom.hom := by
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hsq]
  rw [hg, MonObj.mul_comp, Category.assoc, Category.assoc, hsq']

section Stability

variable {P N : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom P.X.hom]
  [IsAffineHom N.X.hom] {f : P ⟶ N}

/-- If every geometric point is a trivially acting point times an image point, the geometric
differential image is stable under the geometric adjoint action. -/
theorem stable_of_decomposition
    (hdec : ∀ g : Lie.AffinePoints N K, ∃ a' : Lie.AffinePoints P K,
      ∃ c : Lie.AffinePoints N K, (∀ W, adjoint N K c W = W) ∧ g = c * (a' ≫ f.hom.hom))
    (g : Lie.AffinePoints N K) (X : Additive (lieKernel P K)) :
    ∃ Y, Lie.targetMapLinear f K Y = adjoint N K g (Lie.targetMapLinear f K X) := by
  obtain ⟨a', c, hc, rfl⟩ := hdec g
  exact ⟨adjoint P K a' X, by rw [map_mul, Module.End.mul_apply, hc, adjoint_target]⟩

/-- Stability of the geometric differential image and geometric injectivity give stability of
the rational differential image, by Galois descent. -/
theorem stable_rational [CharZero F] [IsAlgClosure F K] [LocallyOfFiniteType P.X.hom]
    [LocallyOfFiniteType N.X.hom] (hinj : Function.Injective (Lie.targetMapLinear f K))
    (hst : ∀ (g : Lie.AffinePoints N K) (X : Additive (lieKernel P K)),
      ∃ Y, Lie.targetMapLinear f K Y = adjoint N K g (Lie.targetMapLinear f K X))
    (g : Lie.AffinePoints N F) (X : Additive (lieKernel P F)) :
    ∃ Y, Lie.targetMapLinear f F Y = adjoint N F g (Lie.targetMapLinear f F X) := by
  obtain ⟨Y', hY'⟩ := hst (Lie.affineMap N (Algebra.ofId F K) g)
    (lieKernelMapLinear P (Algebra.ofId F K) X)
  have hW : Lie.targetMapLinear f K Y' =
      lieKernelMapLinear N (Algebra.ofId F K) (adjoint N F g (Lie.targetMapLinear f F X)) := by
    rw [adjoint_naturality, lieKernelMapLinear_targetMapLinear]
    exact hY'
  have hfix : ∀ σ : K ≃ₐ[F] K, lieKernelMapLinear P σ.toAlgHom Y' = Y' := by
    intro σ
    apply hinj
    rw [← lieKernelMapLinear_targetMapLinear, hW, Lie.lieKernelMapLinear_base_fixed]
  obtain ⟨Y, hY⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K P ⟨Y', hfix⟩
  have hY2 : lieKernelMapLinear P (Algebra.ofId F K) Y = Y' := hY
  refine ⟨Y, Lie.lieKernelMapLinear_base_injective F K N ?_⟩
  rw [lieKernelMapLinear_targetMapLinear, hY2]
  exact hW

end Stability

section Class

local instance baseChangeAffineLevi {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X.hom := by
  change IsAffineHom (Limits.pullback.snd H.X.hom (algebraBaseMap F K))
  infer_instance

variable {G A : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom A.X.hom]

/-- The toral vector of the source maps to the toral vector of the image torus point, given the
compatibility of the maps on cocharacters. -/
theorem vec_torus {a : GaloisPinningData F K A} {d : GaloisPinningData F K G} {f : A ⟶ G}
    {e : (pinningDatum a).Y →ₗ[ℤ] (pinningDatum d).Y}
    (htorus : ∀ y, CommGroupScheme.groupHom y ≫ a.toSplitPinning.inclusion ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map f =
      CommGroupScheme.groupHom (e y) ≫ d.toSplitPinning.inclusion)
    (x : K ⊗[ℤ] (pinningDatum a).Y) :
    vec d (diagramToralPoint (pinningDatum d) K (e.baseChange K x)) =
      Lie.targetMapLinear f K (vec a (diagramToralPoint (pinningDatum a) K x)) := by
  have h := DiagramCentersProof.tensor_ext K
    (F := vec d ∘ₗ diagramToralPoint (pinningDatum d) K ∘ₗ e.baseChange K)
    (G := Lie.targetMapLinear f K ∘ₗ vec a ∘ₗ diagramToralPoint (pinningDatum a) K) fun y => by
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
      rw [vec_cocharacter, vec_cocharacter, ← Lie.kernelBaseChangeLinearEquiv_target]
      congr 1
      apply Additive.toMul.injective
      apply Subtype.ext
      show ((Lie.gmInfinitesimal (1 : K)).val ≫ (CommGroupScheme.groupHom (e y)).hom.hom) ≫
          d.toSplitPinning.inclusion.hom.hom =
        (((Lie.gmInfinitesimal (1 : K)).val ≫ (CommGroupScheme.groupHom y).hom.hom) ≫
          a.toSplitPinning.inclusion.hom.hom) ≫
            ((GroupScheme.baseChange (algebraBaseMap F K)).map f).hom.hom
      have h2 := congrArg (fun φ => (Lie.gmInfinitesimal (1 : K)).val ≫ φ.hom.hom) (htorus y)
      simp only [Grp.comp_hom_hom] at h2 ⊢
      exact h2.symm
  exact LinearMap.congr_fun h x

/-- The rational class of `e(x) + y` is the image of the class of `x` translated by the
central element, for a map with injective geometric differential whose geometric points
generate the target up to trivially acting points. -/
theorem class_eq_of_torus [CharZero F] [IsAlgClosure F K] [LocallyOfFiniteType A.X.hom]
    [LocallyOfFiniteType G.X.hom]
    {a : GaloisPinningData F K A} {d : GaloisPinningData F K G} {f : A ⟶ G}
    {e : (pinningDatum a).Y →ₗ[ℤ] (pinningDatum d).Y}
    (htorus : ∀ y, CommGroupScheme.groupHom y ≫ a.toSplitPinning.inclusion ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map f =
      CommGroupScheme.groupHom (e y) ≫ d.toSplitPinning.inclusion)
    (hinj : Function.Injective (Lie.targetMapLinear f K))
    (hdec : ∀ g : Lie.AffinePoints G K, ∃ a' : Lie.AffinePoints A K,
      ∃ c : Lie.AffinePoints G K, (∀ W, adjoint G K c W = W) ∧ g = c * (a' ≫ f.hom.hom))
    (x : K ⊗[ℤ] (pinningDatum a).Y) (y : DiagramCenter K (pinningDatum d))
    {Z : Additive (lieKernel G F)} (hZ : IsDiagramCentralLie d y Z) :
    stableToralClass d (diagramLiePoint a d e x y) =
      (fun V => Lie.targetMapLinear f F V + Z) ''
        stableToralClass a (diagramToralPoint (pinningDatum a) K x) := by
  have hU : vec d (diagramLiePoint a d e x y) =
      Lie.targetMapLinear f K (vec a (diagramToralPoint (pinningDatum a) K x)) +
        lieKernelMapLinear G (Algebra.ofId F K) Z := by
    rw [diagramLiePoint, map_add, vec_torus htorus, central_eq hZ]
  have hbase : ∀ V, lieKernelMapLinear G (Algebra.ofId F K) (Lie.targetMapLinear f F V + Z) =
      Lie.targetMapLinear f K (lieKernelMapLinear A (Algebra.ofId F K) V) +
        lieKernelMapLinear G (Algebra.ofId F K) Z := by
    intro V
    rw [map_add, lieKernelMapLinear_targetMapLinear]
  ext Y
  constructor
  · intro hY
    obtain ⟨g, hg⟩ := (mem_iff_vec d _ Y).mp hY
    obtain ⟨a', c, hc, rfl⟩ := hdec g
    rw [map_mul, Module.End.mul_apply, hc, hU] at hg
    obtain ⟨V', hV'⟩ : ∃ V', V' =
        adjoint A K a'⁻¹ (vec a (diagramToralPoint (pinningDatum a) K x)) := ⟨_, rfl⟩
    have h1 : adjoint G K (a' ≫ f.hom.hom) (lieKernelMapLinear G (Algebra.ofId F K) (Y - Z)) =
        Lie.targetMapLinear f K (vec a (diagramToralPoint (pinningDatum a) K x)) := by
      rw [map_sub, map_sub, hg, hZ.2, add_sub_cancel_right]
    have hW : lieKernelMapLinear G (Algebra.ofId F K) (Y - Z) = Lie.targetMapLinear f K V' := by
      rw [← adjoint_inv_apply (a' ≫ f.hom.hom) (lieKernelMapLinear G (Algebra.ofId F K) (Y - Z)),
        h1, ← GrpObj.inv_comp, adjoint_target, hV']
    have hfix : ∀ σ : K ≃ₐ[F] K, lieKernelMapLinear A σ.toAlgHom V' = V' := by
      intro σ
      apply hinj
      rw [← lieKernelMapLinear_targetMapLinear, ← hW, Lie.lieKernelMapLinear_base_fixed]
    obtain ⟨V, hV⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F K A ⟨V', hfix⟩
    have hV2 : lieKernelMapLinear A (Algebra.ofId F K) V = V' := hV
    refine ⟨V, (mem_iff_vec a _ V).mpr ⟨a', ?_⟩, ?_⟩
    · rw [hV2, hV', ← adjoint_mul_apply, mul_inv_cancel, map_one, Module.End.one_apply]
    · apply Lie.lieKernelMapLinear_base_injective F K G
      rw [hbase, hV2, ← hW, map_sub, sub_add_cancel]
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨g, hg⟩ := (mem_iff_vec a _ V).mp hV
    refine (mem_iff_vec d _ _).mpr ⟨g ≫ f.hom.hom, ?_⟩
    rw [hbase, map_add, adjoint_target, hg, hZ.2, hU]

end Class

end DiagramLeviCoverProof

open DiagramLeviCoverProof in
/-- Conjugation and rational loci for the preimage of a Levi in the simply connected cover of
the ambient derived group. -/
theorem diagramLeviCover : DiagramLeviCoverStatement := by
  intro F K _ _ _ _ _ p n f hf
  obtain ⟨G, D, C, d, π, A, a, i, j, h, -, hi, hj, hsq, hrange⟩ := hf
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  have : IsAffineHom G.X.hom := h.isConnectedReductive.isAffineHom
  have : IsAffineHom C.X.hom :=
    h.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  have : Mono j.hom.hom := hj.mono_overHom
  have : Mono i.hom.hom := hi.1
  have hinjF : Function.Injective (Lie.targetMapLinear f F) :=
    injective_of_square hsq F (DiagramLieCoverLie.targetMapLinear_injective h)
  have hinjK : Function.Injective (Lie.targetMapLinear f K) :=
    injective_of_square hsq K
      (DiagramLieCoverClass.targetMapLinear_injective_baseChange ⟨D, d, π, h, rfl⟩)
  have hdec : ∀ g : Lie.AffinePoints n.group K, ∃ a' : Lie.AffinePoints p.group K,
      ∃ c : Lie.AffinePoints n.group K, (∀ W, adjoint n.group K c W = W) ∧
        g = c * (a' ≫ f.hom.hom) := by
    intro g
    obtain ⟨a', c, hc, hg⟩ := exists_lift h hi hsq hrange g
    exact ⟨a', c, adjoint_eq_self_of_central i c hc, hg⟩
  have hstK := stable_of_decomposition hdec
  have hstF := stable_rational hinjK hstK
  refine ⟨⟨hinjF, existsUnique_action _ hinjF _ hstF⟩,
    ⟨hinjK, existsUnique_action _ hinjK _ hstK⟩, ?_⟩
  intro e he x y Z hZ
  exact class_eq_of_torus he hinjK hdec x y hZ

end Langlands.Endoscopy.Weighted
