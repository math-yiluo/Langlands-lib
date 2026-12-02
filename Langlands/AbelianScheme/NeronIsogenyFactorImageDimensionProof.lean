import Langlands.AbelianScheme.NeronIsogenyFactorImageDimensionStatement
import Langlands.AbelianScheme.SplitSemiabelianMultiplication
import Langlands.AlgebraicGeometry.FieldSmoothClosedPointStalkDimensionProof
import Langlands.AlgebraicGeometry.StalkSpecializationChain
import Langlands.AlgebraicGeometry.SpecializationChainLifting
import Mathlib.AlgebraicGeometry.Noetherian

/-! # The special image of an isogeny-factor endomorphism has dimension at least `dim A` -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Topology
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open GroupScheme Langlands.AlgebraicGeometry

namespace NeronIsogenyFactorImageDimension

/-- On underlying schemes, the base change of a homomorphism of commutative group schemes
commutes with the first projection of the fibre product. -/
theorem hom_baseChange_map_fst {S T : Scheme.{u}} (b : T ⟶ S) {G H : CommGroupScheme S}
    (φ : G ⟶ H) :
    CommGroupScheme.hom ((CommGroupScheme.baseChange b).map φ) ≫ pullback.fst H.X.hom b =
      pullback.fst G.X.hom b ≫ CommGroupScheme.hom φ :=
  pullback.lift_fst _ _ _

/-- On underlying schemes, the base change of a homomorphism of commutative group schemes
lies over the new base. -/
theorem hom_baseChange_map_snd {S T : Scheme.{u}} (b : T ⟶ S) {G H : CommGroupScheme S}
    (φ : G ⟶ H) :
    CommGroupScheme.hom ((CommGroupScheme.baseChange b).map φ) ≫ pullback.snd H.X.hom b =
      pullback.snd G.X.hom b :=
  pullback.lift_snd _ _ _

/-- On underlying schemes, multiplication by `n` on a base change commutes with the first
projection of the fibre product. -/
theorem hom_nsmul_baseChange_fst {S T : Scheme.{u}} (b : T ⟶ S) (G : CommGroupScheme S)
    (n : ℕ) :
    CommGroupScheme.hom (n • 𝟙 ((CommGroupScheme.baseChange b).obj G)) ≫
        pullback.fst G.X.hom b =
      pullback.fst G.X.hom b ≫ CommGroupScheme.hom (n • 𝟙 G) := by
  have e1 := congrArg (fun x => x.hom.hom.left)
    (SplitSemiabelianMultiplication.groupHom_nsmul_id ((CommGroupScheme.baseChange b).obj G) n)
  have e2 := congrArg (fun x => x.hom.hom.left) (multiplication_baseChange b G.toGrp (n : ℤ))
  have e3 := congrArg (fun x => x.hom.hom.left)
    (SplitSemiabelianMultiplication.groupHom_nsmul_id G n)
  refine (congrArg (· ≫ pullback.fst G.X.hom b) (e1.trans e2.symm)).trans ?_
  refine (pullback.lift_fst _ _ _).trans ?_
  exact congrArg (pullback.fst G.X.hom b ≫ ·) e3.symm

/-- On underlying schemes, multiplication by `n` on a base change lies over the new base. -/
theorem hom_nsmul_baseChange_snd {S T : Scheme.{u}} (b : T ⟶ S) (G : CommGroupScheme S)
    (n : ℕ) :
    CommGroupScheme.hom (n • 𝟙 ((CommGroupScheme.baseChange b).obj G)) ≫
        pullback.snd G.X.hom b = pullback.snd G.X.hom b :=
  Over.w (CommGroupScheme.groupHom (n • 𝟙 ((CommGroupScheme.baseChange b).obj G))).hom.hom

/-- If a morphism into a base change equalizes the base change of `φ` and multiplication by
`n`, then its composite with the first projection equalizes `φ` and multiplication by `n`. -/
theorem comp_fst_eq_of_baseChange {S T X : Scheme.{u}} (b : T ⟶ S) {N : CommGroupScheme S}
    (φ : N ⟶ N) (n : ℕ) (v : X ⟶ pullback N.X.hom b)
    (h : v ≫ CommGroupScheme.hom ((CommGroupScheme.baseChange b).map φ) =
      v ≫ CommGroupScheme.hom (n • 𝟙 ((CommGroupScheme.baseChange b).obj N))) :
    (v ≫ pullback.fst N.X.hom b) ≫ CommGroupScheme.hom φ =
      (v ≫ pullback.fst N.X.hom b) ≫ CommGroupScheme.hom (n • 𝟙 N) :=
  calc (v ≫ pullback.fst N.X.hom b) ≫ CommGroupScheme.hom φ
      = v ≫ (pullback.fst N.X.hom b ≫ CommGroupScheme.hom φ) := Category.assoc _ _ _
    _ = v ≫ (CommGroupScheme.hom ((CommGroupScheme.baseChange b).map φ) ≫
          pullback.fst N.X.hom b) := congrArg (v ≫ ·) (hom_baseChange_map_fst b φ).symm
    _ = (v ≫ CommGroupScheme.hom ((CommGroupScheme.baseChange b).map φ)) ≫
          pullback.fst N.X.hom b := (Category.assoc _ _ _).symm
    _ = (v ≫ CommGroupScheme.hom (n • 𝟙 ((CommGroupScheme.baseChange b).obj N))) ≫
          pullback.fst N.X.hom b := congrArg (· ≫ pullback.fst N.X.hom b) h
    _ = v ≫ (CommGroupScheme.hom (n • 𝟙 ((CommGroupScheme.baseChange b).obj N)) ≫
          pullback.fst N.X.hom b) := Category.assoc _ _ _
    _ = v ≫ (pullback.fst N.X.hom b ≫ CommGroupScheme.hom (n • 𝟙 N)) :=
          congrArg (v ≫ ·) (hom_nsmul_baseChange_fst b N n)
    _ = (v ≫ pullback.fst N.X.hom b) ≫ CommGroupScheme.hom (n • 𝟙 N) :=
          (Category.assoc _ _ _).symm

/-- The unit section of a base change maps to the unit section of the original group. -/
theorem unit_baseChange_fst {S T : Scheme.{u}} (b : T ⟶ S) (G : CommGroupScheme S) :
    η[((CommGroupScheme.baseChange b).obj G).X].left ≫ pullback.fst G.X.hom b =
      b ≫ η[G.X].left := by
  change (Functor.LaxMonoidal.ε (Over.pullback b) ≫
    (Over.pullback b).map η[G.X]).left ≫ _ = _
  simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, pullback.lift_fst,
    Over.ε_pullback_left]
  rw [← Category.assoc]
  congr 1
  change inv (pullback.snd (𝟙 S) b) ≫ pullback.fst (𝟙 S) b = b
  apply (cancel_epi (pullback.snd (𝟙 S) b)).mp
  simp only [IsIso.hom_inv_id_assoc]
  simpa using (pullback.condition (f := 𝟙 S) (g := b))

/-- Every point of a chain of generizations is a generization of its first point. -/
theorem specializes_zero {X : Type*} [TopologicalSpace X] {m : ℕ} (x : Fin (m + 1) → X)
    (h : ∀ i : Fin m, x i.succ ⤳ x i.castSucc) (i : Fin (m + 1)) : x i ⤳ x 0 := by
  induction i using Fin.induction with
  | zero => exact specializes_rfl
  | succ i ih => exact (h i).trans ih

/-- In a discrete valuation ring, a prime ideal containing a nonzero element is the maximal
ideal. -/
theorem eq_closedPoint_of_mem {W : Type u} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] {π : W} (hπ : π ≠ 0) (p : PrimeSpectrum W)
    (hp : π ∈ p.asIdeal) : p = closedPoint W := by
  have hne : p.asIdeal ≠ ⊥ := fun h => hπ (by rw [h, Ideal.mem_bot] at hp; exact hp)
  exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal p.isPrime hne))

end NeronIsogenyFactorImageDimension

open NeronIsogenyFactorImageDimension

/-- The special image of the Néron extension of `f ≫ i`, restricted to a split semiabelian
identity component of the geometric special fibre, has topological Krull dimension at least
`dim A`. -/
theorem neronIsogenyFactorImageDimension : NeronIsogenyFactorImageDimensionStatement.{u} := by
  intro W L _ _ _ _ _ _ A J f i n hn hif d hd N ε hε Ω _ _ τ G j hj hG ε₀ hε₀
  classical
  generalize hb : Spec.map (CommRingCat.ofHom τ) ≫ Spec.algebraMap W (ResidueField W) = b
    at j hj hε₀
  obtain ⟨P⟩ := hG
  have hNsep : IsSeparated N.group.X.hom := N.property.separated
  have hNlft : LocallyOfFiniteType N.group.X.hom := N.property.locallyOfFiniteType
  -- Step 1: the morphism `A ⟶ N` through the generic fibre equalizes `ε` and `[n]`.
  have hgenpre : IsPreimmersion (NeronModelInfra.specGenericFibreInclusion W L) :=
    IsPreimmersion.of_isLocalization (R := W) (S := L) (nonZeroDivisors W)
  have hifC : (commHom i ≫ commHom f : A.toCommGroupScheme ⟶ A.toCommGroupScheme) =
      n • 𝟙 A.toCommGroupScheme := hif
  have hεC : (commHom f ≫ commHom i) ≫ N.genericIso.hom =
      N.genericIso.hom ≫
        (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W L)).map ε := hε
  have hkeyC : (commHom i ≫ N.genericIso.hom) ≫
        (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W L)).map ε =
      (commHom i ≫ N.genericIso.hom) ≫ (n • 𝟙 _) := by
    calc (commHom i ≫ N.genericIso.hom) ≫
          (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion W L)).map ε
        = commHom i ≫ (commHom f ≫ commHom i) ≫ N.genericIso.hom := by
          rw [hεC, Category.assoc]
      _ = (commHom i ≫ commHom f) ≫ (commHom i ≫ N.genericIso.hom) := by
          simp only [Category.assoc]
      _ = n • (commHom i ≫ N.genericIso.hom) := by
          rw [hifC, Preadditive.nsmul_comp, Category.id_comp]
      _ = (commHom i ≫ N.genericIso.hom) ≫ (n • 𝟙 _) := by
          rw [Preadditive.comp_nsmul, Category.comp_id]
  let uS : A.X.left ⟶ pullback N.group.X.hom (NeronModelInfra.specGenericFibreInclusion W L) :=
    CommGroupScheme.hom (commHom i ≫ N.genericIso.hom)
  have hι := comp_fst_eq_of_baseChange (NeronModelInfra.specGenericFibreInclusion W L) ε n uS
    (congrArg CommGroupScheme.hom hkeyC)
  obtain ⟨ιN, hιN⟩ : ∃ x : A.X.left ⟶ N.group.X.left,
      x = uS ≫ pullback.fst N.group.X.hom (NeronModelInfra.specGenericFibreInclusion W L) :=
    ⟨_, rfl⟩
  rw [← hιN] at hι
  -- Step 2: the equalizer of `ε` and `[n]` is a closed subscheme containing the image of `A`.
  have hφw : CommGroupScheme.hom ε ≫ N.group.X.hom = N.group.X.hom :=
    Over.w (CommGroupScheme.groupHom ε).hom.hom
  have hψw : CommGroupScheme.hom (n • 𝟙 N.group) ≫ N.group.X.hom = N.group.X.hom :=
    Over.w (CommGroupScheme.groupHom (n • 𝟙 N.group)).hom.hom
  obtain ⟨lift₀, hlift₀⟩ : ∃ x : N.group.X.left ⟶ pullback N.group.X.hom N.group.X.hom,
      x = pullback.lift (CommGroupScheme.hom ε) (CommGroupScheme.hom (n • 𝟙 N.group))
        (hφw.trans hψw.symm) := ⟨_, rfl⟩
  have hlift₀fst : lift₀ ≫ pullback.fst _ _ = CommGroupScheme.hom ε := by
    rw [hlift₀, pullback.lift_fst]
  have hlift₀snd : lift₀ ≫ pullback.snd _ _ = CommGroupScheme.hom (n • 𝟙 N.group) := by
    rw [hlift₀, pullback.lift_snd]
  let eS := pullback.snd (pullback.diagonal N.group.X.hom) lift₀
  have hE : eS ≫ CommGroupScheme.hom ε = eS ≫ CommGroupScheme.hom (n • 𝟙 N.group) := by
    have h := pullback.condition (f := pullback.diagonal N.group.X.hom) (g := lift₀)
    have h1 := congrArg (· ≫ pullback.fst N.group.X.hom N.group.X.hom) h
    have h2 := congrArg (· ≫ pullback.snd N.group.X.hom N.group.X.hom) h
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
      hlift₀fst, hlift₀snd] at h1 h2
    exact h1.symm.trans h2
  have hEclosed : IsClosed (Set.range eS) := eS.isClosedEmbedding.isClosed_range
  have hιE : ∀ a, ιN a ∈ Set.range eS := by
    have hcond : (ιN ≫ CommGroupScheme.hom ε) ≫ pullback.diagonal N.group.X.hom =
        ιN ≫ lift₀ := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, hlift₀fst]
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, hlift₀snd]
        exact hι
    intro a
    refine ⟨pullback.lift _ _ hcond a, ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
  -- Step 3: a chain of generizations of length `d` at the unit point of `A`.
  have hsubL : Subsingleton (Spec (CommRingCat.of L)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum L))
  let pL : Spec (CommRingCat.of L) := closedPoint L
  have haS : IsClosed ({η[A.X].left pL} : Set A.X.left) := by
    have hr : Set.range η[A.X].left = {η[A.X].left pL} := by
      ext x
      constructor
      · rintro ⟨p, rfl⟩
        exact congrArg η[A.X].left (@Subsingleton.elim (Spec (CommRingCat.of L)) hsubL p pL)
      · rintro rfl
        exact ⟨pL, rfl⟩
    rw [← hr]
    exact η[A.X].left.isClosedEmbedding.isClosed_range
  have hdim := fieldSmoothClosedPointStalkDimension L A.X.left A.X.hom d hd _ haS
  obtain ⟨a, ha0, haspec, hane⟩ :=
    SpecializationChain.exists_chain_of_le_ringKrullDim_stalk _ hdim.ge
  -- the map `A ⟶ N` has no specializations inside its fibres
  have hif' : AbelianScheme.groupHom i ≫ AbelianScheme.groupHom f =
      multiplication A.toGrp (n : ℤ) :=
    (congrArg (fun x : A.toCommGroupScheme ⟶ A.toCommGroupScheme =>
      CommGroupScheme.groupHom x) hif).trans
      (SplitSemiabelianMultiplication.groupHom_nsmul_id A.toCommGroupScheme n)
  have hAfin : IsFinite (multiplication A.toGrp (n : ℤ)).hom.hom.left :=
    (fieldMultiplicationIsogeny L A.toGrp A.smooth A.proper A.geometricallyConnected n hn).1
  have hinv : CommGroupScheme.hom (commHom i ≫ N.genericIso.hom) ≫
      CommGroupScheme.hom N.genericIso.inv = AbelianScheme.hom i := by
    rw [← CommGroupScheme.hom_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hmul : (multiplication A.toGrp (n : ℤ)).hom.hom.left =
      AbelianScheme.hom i ≫ AbelianScheme.hom f :=
    (congrArg (fun x => x.hom.hom.left) hif').symm
  have hιne : ∀ k : Fin d, ιN (a k.succ) ≠ ιN (a k.castSucc) := by
    intro k heq
    rw [hιN, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at heq
    have h1 := (pullback.fst N.group.X.hom
      (NeronModelInfra.specGenericFibreInclusion W L)).isEmbedding.injective heq
    have h2 : AbelianScheme.hom i (a k.succ) = AbelianScheme.hom i (a k.castSucc) := by
      have e1 := congrArg (CommGroupScheme.hom N.genericIso.inv) h1
      have e2 : ∀ x, CommGroupScheme.hom N.genericIso.inv (uS x) = AbelianScheme.hom i x :=
        fun x => (Scheme.Hom.comp_apply _ _ x).symm.trans (congrArg (fun m => m x) hinv)
      exact (e2 (a k.succ)).symm.trans (e1.trans (e2 (a k.castSucc)))
    have h4 : (multiplication A.toGrp (n : ℤ)).hom.hom.left (a k.succ) =
        (multiplication A.toGrp (n : ℤ)).hom.hom.left (a k.castSucc) := by
      rw [hmul, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h2]
    exact hane k (SpecializationChain.eq_of_specializes_of_apply_eq _ (haspec k) h4)
  -- Step 4: the unit points and a uniformizer.
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hπm : π ∈ maximalIdeal W := (IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit
  let s : Spec (CommRingCat.of W) := closedPoint W
  let z := η[N.group.X].left s
  have hunitN : ∀ p, N.group.X.hom (η[N.group.X].left p) = p := by
    intro p
    rw [← Scheme.Hom.comp_apply, Over.w η[N.group.X]]
    rfl
  have hιη : η[A.X].left ≫ ιN =
      NeronModelInfra.specGenericFibreInclusion W L ≫ η[N.group.X].left := by
    have h1 : η[A.X].left ≫ uS = η[((CommGroupScheme.baseChange
          (NeronModelInfra.specGenericFibreInclusion W L)).obj N.group).X].left :=
      congrArg (fun x => x.left)
        (IsMonHom.one_hom (CommGroupScheme.groupHom (commHom i ≫ N.genericIso.hom)).hom.hom)
    rw [hιN, ← Category.assoc]
    exact (congrArg (· ≫ pullback.fst N.group.X.hom
      (NeronModelInfra.specGenericFibreInclusion W L)) h1).trans
      (unit_baseChange_fst (NeronModelInfra.specGenericFibreInclusion W L) N.group)
  have hιa0 : ιN (a 0) =
      η[N.group.X].left (NeronModelInfra.specGenericFibreInclusion W L pL) := by
    rw [ha0]
    exact SplitSemiabelianMultiplication.apply_eq_of_comp_eq hιη pL
  let sec : Γ(N.group.X.left, ⊤) :=
    N.group.X.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of W)).inv π)
  have hmemB : ∀ x : N.group.X.left,
      x ∈ N.group.X.left.basicOpen sec ↔ π ∉ (N.group.X.hom x).asIdeal := by
    intro x
    rw [← Scheme.preimage_basicOpen_top]
    change N.group.X.hom x ∈ (Spec (CommRingCat.of W)).basicOpen _ ↔ _
    rw [basicOpen_eq_of_affine]
    rfl
  have hzB : z ∉ N.group.X.left.basicOpen sec := by
    rw [hmemB, hunitN]
    exact not_not.mpr hπm
  have hgenB : η[N.group.X].left (NeronModelInfra.specGenericFibreInclusion W L pL) ∈
      N.group.X.left.basicOpen sec := by
    rw [hmemB, hunitN]
    change π ∉ Ideal.comap (algebraMap W L) pL.asIdeal
    rw [Ideal.mem_comap]
    intro hmem
    have hunit : IsUnit (algebraMap W L π) :=
      isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective W L)).mpr hπ0)
    exact (IsLocalRing.mem_maximalIdeal _).mp hmem hunit
  -- Step 5: the chain `z, ιN (a 0), …, ιN (a d)` and Krull's principal ideal theorem at `z`.
  let c : Fin (d + 2) → N.group.X.left := Fin.cons z (fun k => ιN (a k))
  have hcspec : ∀ k : Fin (d + 1), c k.succ ⤳ c k.castSucc := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · change ιN (a 0) ⤳ z
      rw [hιa0]
      exact (specializes_closedPoint
        (NeronModelInfra.specGenericFibreInclusion W L pL)).map (Scheme.Hom.continuous _)
    · change ιN (a k.succ) ⤳ ιN (a k.castSucc)
      exact (haspec k).map (Scheme.Hom.continuous _)
  have hcne : ∀ k : Fin (d + 1), c k.succ ≠ c k.castSucc := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · change ιN (a 0) ≠ z
      rw [hιa0]
      intro h
      exact hzB (h ▸ hgenB)
    · change ιN (a k.succ) ≠ ιN (a k.castSucc)
      exact hιne k
  have hW : IsLocallyNoetherian N.group.X.left :=
    LocallyOfFiniteType.isLocallyNoetherian N.group.X.hom
  obtain ⟨y, hy0, hyB, hcy, hyspec, hyne⟩ :=
    SpecializationChain.exists_chain_in_zeroLocus z sec hzB c rfl hcspec hcne
  have hyE : ∀ k, y k ∈ Set.range eS := fun k =>
    (hcy k).mem_closed hEclosed (hιE (a (Fin.last d)))
  have hyS : ∀ k, N.group.X.hom (y k) = s := by
    intro k
    have h := hyB k
    rw [hmemB, not_not] at h
    exact eq_closedPoint_of_mem hπ0 _ h
  -- Step 6: lift the chain to the geometric special fibre, starting at the unit of `G`.
  have hsubκ : Subsingleton (Spec (CommRingCat.of (ResidueField W))) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (ResidueField W)))
  have hg₀pre : IsClosedImmersion (Spec.algebraMap W (ResidueField W)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hh₀flat : Flat (Spec.map (CommRingCat.ofHom τ)) := by
    rw [Flat.SpecMap_iff]
    let _ : Algebra (ResidueField W) Ω := τ.toAlgebra
    exact (inferInstance : Module.Flat (ResidueField W) Ω)
  have hlocal : IsLocalHom (algebraMap W (ResidueField W)) :=
    inferInstanceAs (IsLocalHom (IsLocalRing.residue W))
  have hg₀s : Spec.algebraMap W (ResidueField W) (closedPoint (ResidueField W)) = s :=
    Spec_closedPoint (f := CommRingCat.ofHom (algebraMap W (ResidueField W)))
  have hbs : ∀ p, b p = s := by
    intro p
    rw [← hb, Scheme.Hom.comp_apply, Subsingleton.elim (Spec.map (CommRingCat.ofHom τ) p)
      (closedPoint (ResidueField W)), hg₀s]
  have hyR : ∀ k, N.group.X.hom (y k) ∈ Set.range (Spec.algebraMap W (ResidueField W)) :=
    fun k => ⟨closedPoint (ResidueField W), hg₀s.trans (hyS k).symm⟩
  have hlift : ∀ x₀ : ↥(pullback N.group.X.hom b), pullback.fst N.group.X.hom b x₀ = y 0 →
      ∃ x : Fin (d + 1) → ↥(pullback N.group.X.hom b), x 0 = x₀ ∧
        (∀ k, pullback.fst N.group.X.hom b (x k) = y k) ∧
          ∀ k : Fin d, x k.succ ⤳ x k.castSucc := by
    subst hb
    exact SpecializationChain.exists_lift_pullback_fst N.group.X.hom
      (Spec.algebraMap W (ResidueField W)) (Spec.map (CommRingCat.ofHom τ)) y hyR hyspec
  let jj : G.X.left ⟶ pullback N.group.X.hom b := CommGroupScheme.hom j
  let pΩ : Spec (CommRingCat.of Ω) := closedPoint Ω
  have hjη : η[G.X].left ≫ jj ≫ pullback.fst N.group.X.hom b = b ≫ η[N.group.X].left := by
    have h1 : η[G.X].left ≫ jj = η[((CommGroupScheme.baseChange b).obj N.group).X].left :=
      congrArg (fun x => x.left) (IsMonHom.one_hom (CommGroupScheme.groupHom j).hom.hom)
    rw [← Category.assoc]
    exact (congrArg (· ≫ pullback.fst N.group.X.hom b) h1).trans (unit_baseChange_fst b N.group)
  have hx₀ : pullback.fst N.group.X.hom b (jj (η[G.X].left pΩ)) = y 0 := by
    rw [hy0]
    exact (SplitSemiabelianMultiplication.apply_eq_of_comp_eq hjη pΩ).trans
      (congrArg η[N.group.X].left (hbs pΩ))
  obtain ⟨x, hx0, hxy, hxspec⟩ := hlift _ hx₀
  have hjo : IsOpenImmersion jj := hj.isOpenImmersion
  have hxj : ∀ k, x k ∈ Set.range jj := fun k =>
    (specializes_zero x hxspec k).mem_open jj.isOpenEmbedding.isOpen_range
      (by rw [hx0]; exact ⟨_, rfl⟩)
  choose gp hgp using hxj
  have hgspec : ∀ k : Fin d, gp k.succ ⤳ gp k.castSucc := by
    intro k
    rw [← jj.isOpenEmbedding.toIsInducing.specializes_iff, hgp, hgp]
    exact hxspec k
  have hgne : ∀ k : Fin d, gp k.succ ≠ gp k.castSucc := by
    intro k h
    apply hyne k
    rw [← hxy, ← hxy, ← hgp, ← hgp, h]
  -- Step 7: `ε₀` agrees with multiplication by `n` over the equalizer.
  let mG : G.X.left ⟶ G.X.left := CommGroupScheme.hom (n • 𝟙 G)
  let bε : pullback N.group.X.hom b ⟶ pullback N.group.X.hom b :=
    CommGroupScheme.hom ((CommGroupScheme.baseChange b).map ε)
  let bn : pullback N.group.X.hom b ⟶ pullback N.group.X.hom b :=
    CommGroupScheme.hom (n • 𝟙 ((CommGroupScheme.baseChange b).obj N.group))
  have hbεfst : bε ≫ pullback.fst N.group.X.hom b =
      pullback.fst N.group.X.hom b ≫ CommGroupScheme.hom ε :=
    hom_baseChange_map_fst b ε
  have hbεsnd : bε ≫ pullback.snd N.group.X.hom b = pullback.snd N.group.X.hom b :=
    hom_baseChange_map_snd b ε
  have hbnfst : bn ≫ pullback.fst N.group.X.hom b =
      pullback.fst N.group.X.hom b ≫ CommGroupScheme.hom (n • 𝟙 N.group) :=
    hom_nsmul_baseChange_fst b N.group n
  have hbnsnd : bn ≫ pullback.snd N.group.X.hom b = pullback.snd N.group.X.hom b :=
    hom_nsmul_baseChange_snd b N.group n
  have hε₀S : CommGroupScheme.hom ε₀ ≫ jj = jj ≫ bε := congrArg CommGroupScheme.hom hε₀
  have hmGS : mG ≫ jj = jj ≫ bn := by
    have h3 : (n • 𝟙 G) ≫ j = j ≫ (n • 𝟙 _) := by
      rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]
    exact congrArg CommGroupScheme.hom h3
  have hagree : ∀ {T : Scheme.{u}} (t : T ⟶ G.X.left) (e : T ⟶ _),
      t ≫ jj ≫ pullback.fst N.group.X.hom b = e ≫ eS →
        t ≫ CommGroupScheme.hom ε₀ = t ≫ mG := by
    intro T t e h
    rw [← cancel_mono jj, Category.assoc, Category.assoc, hε₀S, hmGS]
    apply pullback.hom_ext
    · simp only [Category.assoc, hbεfst, hbnfst]
      rw [reassoc_of% h, reassoc_of% h, hE]
    · simp only [Category.assoc, hbεsnd, hbnsnd]
  have hagreePt : ∀ k, CommGroupScheme.hom ε₀ (gp k) = mG (gp k) := by
    intro k
    obtain ⟨e, he⟩ := hyE k
    have hpt : eS e = (jj ≫ pullback.fst N.group.X.hom b) (gp k) := by
      rw [Scheme.Hom.comp_apply, hgp, hxy, he]
    obtain ⟨w, -, hw2⟩ := Scheme.Pullback.exists_preimage_pullback e (gp k) hpt
    have hT := hagree (pullback.snd eS (jj ≫ pullback.fst N.group.X.hom b))
      (pullback.fst _ _) pullback.condition.symm
    rw [← hw2, ← Scheme.Hom.comp_apply, hT, Scheme.Hom.comp_apply]
  -- Step 8: multiplication by `n` on `G` is locally quasi-finite; conclude.
  have hjw : jj ≫ pullback.snd N.group.X.hom b = G.X.hom :=
    Over.w (CommGroupScheme.groupHom j).hom.hom
  have hGsep : IsSeparated G.X.hom := by
    rw [← hjw]
    infer_instance
  have hGlft : LocallyOfFiniteType G.X.hom := by
    rw [← hjw]
    infer_instance
  have hmG : mG = (multiplication G.toGrp (n : ℤ)).hom.hom.left :=
    congrArg (fun x => x.hom.hom.left) (SplitSemiabelianMultiplication.groupHom_nsmul_id G n)
  have hlqf : LocallyQuasiFinite mG := by
    rw [hmG]
    exact SplitSemiabelianMultiplication.locallyQuasiFinite_multiplication P n hn
  refine SpecializationChain.le_topologicalKrullDim_subset_of_chain
    (fun k => mG (gp k)) (fun k => ⟨gp k, hagreePt k⟩) (fun k => ?_) (fun k h => ?_)
  · exact (hgspec k).map (Scheme.Hom.continuous _)
  · exact hgne k (SpecializationChain.eq_of_specializes_of_apply_eq _ (hgspec k) h)

end Langlands.AbelianScheme
