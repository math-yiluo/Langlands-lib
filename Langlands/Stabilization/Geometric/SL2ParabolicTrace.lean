import Langlands.Stabilization.Geometric.LeviTraceReduction
import Langlands.Stabilization.Geometric.SL2GeometricFactor
import Langlands.GroupScheme.Absolute.BorelContaining

/-! # The invariant parabolic difference for split SL₂ -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme Langlands.GMFamily
open SpecialLinear.BinaryUpper Langlands.Stabilization.Ordinary.TestRestrictions
open scoped CategoryTheory.MonObj Classical RealInnerProductSpace

universe u v w r

namespace Langlands.Stabilization.Geometric

section

variable {B S : Scheme.{u}} {M G M' G' : GroupScheme B}
    {i : M ⟶ G} {j : M' ⟶ G'}

theorem ambientHeight_comp (f : M ⟶ G) (g : G ⟶ G') (x : HeightSpace M) :
    ambientHeight (f ≫ g) x = ambientHeight g (ambientHeight f x) := by
  simp only [ambientHeight, LinearMap.coe_mk, AddHom.coe_mk, characterRestrict_comp]
  rfl

theorem ambientHeight_id (x : HeightSpace M) : ambientHeight (𝟙 M) x = x := by
  change x.comp (characterRestrict (𝟙 M)) = x
  rw [characterRestrict_id]
  rfl

/-- The map on kernels attached to a commutative square. -/
def mapRelativeHeight (e : M ⟶ M') (d : G ⟶ G') (h : i ≫ d = e ≫ j) :
    relativeHeight i →ₗ[ℝ] relativeHeight j :=
  (ambientHeight e).restrict fun x hx => by
    change ambientHeight i x = 0 at hx
    change ambientHeight j (ambientHeight e x) = 0
    rw [← ambientHeight_comp, ← h, ambientHeight_comp, hx, map_zero]

/-- Transport the relative height space to isomorphic models of the pair. -/
def relativeHeightEquiv (e : M ≅ M') (d : G ≅ G') (h : i ≫ d.hom = e.hom ≫ j) :
    relativeHeight i ≃ₗ[ℝ] relativeHeight j where
  toLinearMap := mapRelativeHeight e.hom d.hom h
  invFun := mapRelativeHeight e.inv d.inv (show j ≫ d.inv = e.inv ≫ i by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  left_inv x := by
    apply Subtype.ext
    change ambientHeight e.inv (ambientHeight e.hom x.val) = x.val
    rw [← ambientHeight_comp, Iso.hom_inv_id, ambientHeight_id]
  right_inv x := by
    apply Subtype.ext
    change ambientHeight e.hom (ambientHeight e.inv x.val) = x.val
    rw [← ambientHeight_comp, Iso.inv_hom_id, ambientHeight_id]

theorem projectRelative_bijective_congr (b : S ⟶ B) (e : M ≅ M') (d : G ≅ G')
    (h : i ≫ d.hom = e.hom ≫ j) :
    Function.Bijective (projectRelative b i) ↔ Function.Bijective (projectRelative b j) := by
  let F := GroupScheme.baseChange b
  have hh : F.map i ≫ (F.mapIso d).hom = (F.mapIso e).hom ≫ F.map j := by
    simp only [Functor.mapIso_hom, ← Functor.map_comp, h]
  let a := relativeHeightEquiv e d h
  let c := relativeHeightEquiv (F.mapIso e) (F.mapIso d) hh
  have he : a ∘ projectRelative b i = projectRelative b j ∘ c := by
    funext x
    exact Subtype.ext (ambientHeight_projectHeight b e.hom x.val)
  rw [← Function.Bijective.of_comp_iff' a.bijective, he, Function.Bijective.of_comp_iff _ c.bijective]

end

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {TV : GeometricTests ζ V} {P : ParabolicTerms.{u,v,w,r} TV}

/-- A single-component realization of the parabolic data with the diagonal
Levi in split `SL₂` and trivial central torus. -/
structure SL2ParabolicData (P : ParabolicTerms.{u,v,w,r} TV) where
  M : P.Levi
  unique : ∀ N, N = M
  m : (P.term M).M.Index
  singleG : Subsingleton G.Index
  singleM : Subsingleton (P.term M).M.Index
  ambient : (G.component ((P.term M).embedding.index m)).G ≅
    SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)
  torus : ((P.term M).M.component m).G ≅
    (Diagonalizable.groupScheme (CommRingCat.of F) DiagonalLattice).toGrp
  diagonal : (P.term M).embedding.map m ≫ ambient.hom =
    torus.hom ≫ diagonalInclusion (CommRingCat.of F)
  trivialCenter : ∀ U : Over (Spec (CommRingCat.of F)), Subsingleton (U ⟶ Z.Z.toGrp.X)
  weyl : P.weylCard = sl2WeylOrder F
  internal : (P.term M).weylCard = (⊤ : Subgroup (sl2Diagonal F)).relIndex
    (Subgroup.normalizer (⊤ : Subgroup (sl2Diagonal F)))

namespace SL2ParabolicData

variable (K : SL2ParabolicData P) (hs : SL2GeometricFactor.{u})

include K in
theorem trivialCharacter (z : AdelicGroupPoints F Z.Z.toGrp) : ζ.character z = 1 := by
  have : Subsingleton (AdelicGroupPoints F Z.Z.toGrp) := K.trivialCenter _
  rw [Subsingleton.elim z 1, map_one]

private theorem borelSelf {k : Type u} [Field k]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (hT : IsSplitTorus T.toGrp) :
    IsBorelSubgroup (𝟙 T.toGrp) := by
  refine ⟨?_, hT.smooth, hT.connectedSpace, isSolvableGroupScheme_of_commutative, ?_⟩
  · change IsClosedImmersion (𝟙 T.toGrp.X.left)
    infer_instance
  intro B i f hi _ _ _ hfi
  have : IsClosedImmersion i.hom.hom.left := hi
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  refine ⟨i, hfi, ?_⟩
  have he : (i ≫ f) ≫ i = 𝟙 B ≫ i := by rw [Category.assoc, hfi, Category.comp_id, Category.id_comp]
  exact Grp.hom_ext _ _ ((cancel_mono i.hom.hom).mp (congrArg (fun g => g.hom.hom) he))

theorem quasiSplit : (P.term K.M).M.toMultipleGroup.IsQuasiSplit := by
  let T := Diagonalizable.groupScheme (CommRingCat.of F) DiagonalLattice
  have ht : IsSplitTorus T.toGrp :=
    Diagonalizable.isSplitTorus (CommRingCat.of F) (AddEquiv.refl DiagonalLattice.{u})
  refine ⟨K.m, IsQuasiSplit.of_iso K.torus
    ⟨ht.isConnectedReductive, T.toGrp, 𝟙 _, borelSelf T ht, ?_⟩⟩
  rw [CategoryTheory.Functor.map_id]
  exact borelSelf ((CommGroupScheme.baseChange (toAlgebraicClosure F)).obj T)
    (ht.baseChange (toAlgebraicClosure F))

theorem coefficients (x : (P.term K.M).basis.Γ) :
    (P.term K.M).coefficients.aEnd x = (P.term K.M).coefficients.a x := by
  simp only [CoefficientFamilies.aEnd, CoefficientFamilies.a, CoefficientFamilies.endoscopicCoordinates,
    CoefficientFamilies.residualCoordinates, CoefficientFibre.endoscopicCoeff,
    CoefficientFibre.stableCoeff, CoefficientFibre.residual, decide_eq_true K.quasiSplit,
    ite_true, LinearEquiv.symm_apply_apply, add_sub_cancel, LinearEquiv.apply_symm_apply]

include hs in
theorem weylRatio : P.weylRatio K.M = 1 / 2 := by
  rw [ParabolicTerms.weylRatio, K.weyl, K.internal, Subgroup.relIndex_top_left,
    Nat.cast_one, one_div]
  exact (hs F V).2.2.2

include hs in
theorem places : P.places K.M K.m = Finset.univ.filter (fun v : V => v.val.isRight) := by
  ext v
  rw [ParabolicTerms.places, mem_distinguished, mem_geometricPlaces,
    projectRelative_bijective_congr _ K.torus K.ambient K.diagonal,
    ← mem_geometricPlaces, (hs F V).1]
  simp only [Finset.mem_filter, v.property, Finset.mem_univ]

/-- The two roots in the coordinate of the diagonal cocharacter. -/
def roots : Finset ℝ := {2, -2}

private theorem innerReal (x y : ℝ) : ⟪x, y⟫ = y * x := rfl

theorem rootSet : IsRootSet roots := by
  refine ⟨by norm_num [roots], ?_, ?_⟩
  · intro α hα β hβ
    simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hα hβ
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl <;>
      norm_num [roots, innerReal]
  · intro α hα β hβ
    simp only [roots, Finset.mem_insert, Finset.mem_singleton] at hα hβ
    rcases hα with rfl | rfl <;> rcases hβ with rfl | rfl
    · exact ⟨2, by norm_num [innerReal]⟩
    · exact ⟨-2, by norm_num [innerReal]⟩
    · exact ⟨-2, by norm_num [innerReal]⟩
    · exact ⟨2, by norm_num [innerReal]⟩

theorem regular (x : ℝ) (hx : x ≠ 0) : leviSpaceOf roots x = ⊤ := by
  have h : roots.filter (fun α => ⟪α, x⟫ = 0) = ∅ := by
    ext α
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, innerReal]
    intro h
    exact rootSet.1 ((mul_eq_zero.mp h.2).resolve_left hx ▸ h.1)
  refine eq_top_iff.mpr fun z _ => ?_
  rw [leviSpaceOf, h, Submodule.mem_iInf]
  intro α
  rw [Submodule.mem_iInf]
  exact fun hn => (Finset.notMem_empty α hn).elim

theorem torusLevi : IsLeviSpace roots ⊤ := ⟨1, (regular 1 one_ne_zero).symm⟩

theorem proper : (⊤ : Submodule ℝ ℝ) ≠ centralSpace roots := by
  intro h
  have hm : (1 : ℝ) ∈ centralSpace roots := h ▸ Submodule.mem_top
  simp only [centralSpace, Submodule.mem_iInf,
    Submodule.mem_orthogonal_singleton_iff_inner_right] at hm
  have := hm 2 (by simp [roots])
  norm_num [innerReal] at this

theorem onlyTorus {L : Submodule ℝ ℝ} (hl : L ∈ leviSpaces roots ⊤)
    (hn : L ≠ centralSpace roots) : L = ⊤ := by
  obtain ⟨x, rfl⟩ := ((mem_leviSpaces_iff rootSet torusLevi L).mp hl).2
  by_cases hx : x = 0
  · subst x
    exact (hn (by simp [leviSpaceOf, centralSpace])).elim
  exact regular x hx

variable {H : V → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]
    {X : V → Type*} [∀ i, Nonempty (X i)]
    {p : MultilinearMap ℂ H TV.space} (D : ProductEvaluation p X)
    (C J : ∀ i, Submodule ℂ (H i))
    (E : EpsilonData (P.places K.M K.m) J (P.term K.M).basis.Γ)

/-- The binary laws with common torus values, the two full weighted
values, and the local comparisons at infinite and finite places. -/
def Binary (f : ∀ i, H i) (o : V) (x : (P.term K.M).basis.Γ) : Prop :=
  ∃ T U : SplittingTable V (⊤ : Submodule ℝ ℝ),
    T.Splits o roots ∧ U.Splits o roots ∧ U.ordinary = T.ordinary ∧
    T.value Finset.univ (centralSpace roots) = (P.term K.M).weighted x (p f) ∧
    U.value Finset.univ (centralSpace roots) = (P.term K.M).endoscopicWeighted x (p f) ∧
    (∀ i, T.ordinary i = E.b i (f i) (E.loc x i)) ∧
    (∀ i : V, ¬i.val.isRight → U.value {i} (centralSpace roots) = T.value {i} (centralSpace roots)) ∧
    ∀ v : P.places K.M K.m, ∀ hv : f v ∈ J v,
      U.value {v.val} (centralSpace roots) - T.value {v.val} (centralSpace roots) =
        E.a v ⟨f v, hv⟩ (E.loc x v)

include hs in
theorem difference (f : ∀ i, H i) (hf : ∀ i, f i ∈ J i) (o : V)
    (x : (P.term K.M).basis.Γ) (hb : K.Binary (p := p) J E f o x) :
    (P.term K.M).endoscopicWeighted x (p f) - (P.term K.M).weighted x (p f) =
      E.localized D (p f) x := by
  obtain ⟨T, U, ht, hu, he, ht', hu', hval, hi, hv⟩ := hb
  have hagree : ∀ s : Finset V, s.Nonempty → ∀ L ∈ leviSpaces roots ⊤,
      L ≠ centralSpace roots → U.value s L = T.value s L := by
    intro s hne L hl hn
    rw [onlyTorus hl hn, U.at_self s hne, T.at_self s hne, he]
  change _ = D.epsilonExtension (P.places K.M K.m) J E.a E.b (p f) (E.loc x)
  rw [← ht', ← hu', T.difference U o rootSet torusLevi proper ht hu hagree _ (Finset.mem_univ _),
    D.epsilonExtension_product _ _ _ _ _ (E.allowed_of_mem hf)]
  let a := (PlaceFactors.mk (fun i => U.value {i} (centralSpace roots) -
    T.value {i} (centralSpace roots)) T.ordinary).term
  change ∑ i, a i = _
  have hz : ∀ i ∈ (Finset.univ : Finset V), i ∉ P.places K.M K.m → a i = 0 := by
    intro i _ hn
    rw [K.places hs, Finset.mem_filter, and_iff_right (Finset.mem_univ i)] at hn
    simp only [a, PlaceFactors.term, hi i hn, sub_self, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ _) hz, ← Finset.sum_attach _ a, epsilonFormula]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [a, PlaceFactors.term, dite_eq_left (hf v), hv v (hf v), hval]

include hs in
/-- The split rank-one specialization of (3.13) from the binary laws and
local and torus trace inputs, on the intersection defining `ℋ⁰_M`. -/
theorem sub_par_trace (h : ∀ t, P.FiniteAt t)
    (hb : ∀ f, AtTwo C f → (∀ i, f i ∈ J i) → ∃ o, ∀ x, K.Binary (p := p) J E f o x)
    (Y : TraceExpansion (P.term K.M).toCase ↥(P.places K.M K.m))
    (ho : GeometricExpansionStatement.{u,v,w,r}) (empty : IsEmpty Y.levis.Index)
    (hex : ∀ g, Y.trace.invariant g - (P.term K.M).coefficients.invariantForm .orbital g =
      ∑ᶠ j, Y.terms.ratio j * ∑ᶠ x ∈ (Y.terms.inner j).Γ,
        (Y.levis.levi j).M.C.a x * Y.terms.I j x g)
    (L : E.LocalLifts C Y.tests (P.term K.M).basis.invariant)
    (t : TV.space) (ht : t ∈ twoPlaceZero p C Set.univ J) :
    P.endoscopicPar t - P.invariantPar t = (1 / 2 : ℂ) * Y.hatInvariant (E.localized D t) := by
  have hy : Y.InvariantInput := ⟨hex, fun j => (empty.false j).elim⟩
  have hall : ∀ N x, (P.term N).coefficients.aEnd x = (P.term N).coefficients.a x := by
    intro N
    rw [K.unique N]
    exact K.coefficients
  let S := twoPlaceZero p C Set.univ J
  have eq : (P.endoscopicParForm h - P.invariantParForm h).domRestrict S =
      (1 / 2 : ℂ) • (Y.hatInvariant.comp (E.localized D)).domRestrict S := by
    unfold S
    rw [D.twoPlaceZero_eq C J]
    apply ProductEvaluation.ext_products
    rintro f ⟨hf, hj⟩
    obtain ⟨o, ho'⟩ := hb f hf hj
    have hmem : p f ∈ twoPlaceZero p C Set.univ J := by
      rw [D.twoPlaceZero_eq C J]
      exact product_mem ⟨hf, hj⟩
    change P.endoscopicParForm h (p f) - P.invariantParForm h (p f) =
      (1 / 2 : ℂ) * Y.hatInvariant (E.localized D (p f))
    rw [P.endoscopicParForm_apply, P.invariantParForm_apply, P.sub_par_eq_sum (p f) (h _) hall,
      Finset.sum_eq_single_of_mem K.M (Finset.mem_univ _) (fun N _ hn => (hn (K.unique N)).elim),
      K.weylRatio hs, Y.hatInvariant_apply ho hy (E.localized D (p f)) (L.invariant D _ hmem)]
    exact congrArg (_ * ·) (finsum_congr fun x => congrArg ((P.term K.M).coefficients.a x * ·)
      (K.difference hs D J E f hj o x (ho' x)))
  rw [← P.endoscopicParForm_apply h, ← P.invariantParForm_apply h]
  exact DFunLike.congr_fun eq ⟨t, ht⟩

end SL2ParabolicData
end Langlands.Stabilization.Geometric
