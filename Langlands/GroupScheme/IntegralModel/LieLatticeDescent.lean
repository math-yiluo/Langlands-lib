import Langlands.GroupScheme.IntegralModel.LieLatticeDescentStatement

/-! # Descent of Lie lattices along a coefficient square

Let `R → A` be a map of integral domains with fraction fields `K → L`, such that an
element of `K` whose image in `L` lies in `A` already lies in `R`. For an affine group `G` over
`K` and an integral model `𝒢` over `R` of `G`, a vector `Y ∈ Lie(G)` lies in the Lie lattice
`Lie(𝒢)` as soon as its base change `Y_L ∈ Lie(G_L)` lies in `Lie(𝒢_A)`
(`IntegralModel.mem_lieLattice_of_baseChangeMap_mem`). Together with the converse
`IntegralModel.baseChangeMap_mem_lieLattice`, this gives `Lie(𝒢) = Lie(G) ∩ Lie(𝒢_A)`. For
the maximal unramified extension of a nonarchimedean local field this is
`IntegralModel.baseChangeMap_mem_lieLattice_baseChangeUnramified_iff`. The theorem
`IntegralModel.lieLatticeDescent` proves the statement `IntegralModel.LieLatticeDescentStatement`.

The proof works with points. A vector of `Lie(G)` is a `K[ε]`-point of `𝒢`; it comes from
`Lie(𝒢)` exactly when it comes from an `R[ε]`-point. The coordinates of the `K[ε]`-point become
coordinates in `A[ε]` after extension to `L[ε]`, so they lie in `K[ε] ∩ A[ε] = R[ε]`
(`Lie.exists_affineMap_eq_of_affineMap_eq`). The reduction of the resulting `R[ε]`-point is
trivial because `𝒢(R) → 𝒢(K)` is injective.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace Lie

variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R))
variable {A B C D : Type u} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [CommRing C] [Algebra R C] [CommRing D] [Algebra R D]

/-- **Descent of points of an affine group scheme.** Let `f : A → B` be injective, and let
`g : B → D`, `h : C → D` be algebra maps such that an element of `B` whose image under `g`
lies in the image of `h` lies in the image of `f`. If a `B`-point `x` and a `C`-point `w`
have the same image in `D`, then `x` comes from an `A`-point. -/
theorem exists_affineMap_eq_of_affineMap_eq [IsAffineHom G.X.hom]
    (f : A →ₐ[R] B) (hf : Function.Injective f) (g : B →ₐ[R] D) (h : C →ₐ[R] D)
    (hfgh : ∀ b : B, g b ∈ Set.range h → b ∈ Set.range f)
    {x : AffinePoints G B} {w : AffinePoints G C}
    (hxw : affineMap G g x = affineMap G h w) :
    ∃ x' : AffinePoints G A, affineMap G f x' = x := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨E, ⟨e⟩⟩ := (essImage_algSpec (G := G.X)).mpr this
  let a := algSpec.fullyFaithful.preimage (x ≫ e.inv)
  let c := algSpec.fullyFaithful.preimage (w ≫ e.inv)
  have ha : (algSpec R).map a = x ≫ e.inv :=
    algSpec.fullyFaithful.map_preimage _
  have hc : (algSpec R).map c = w ≫ e.inv :=
    algSpec.fullyFaithful.map_preimage _
  have hgc : (CommAlgCat.ofHom g).op ≫ a = (CommAlgCat.ofHom h).op ≫ c := by
    apply (algSpec R).map_injective
    simpa only [Functor.map_comp, ha, hc, Category.assoc, affineMap_apply] using
      congrArg (fun z => z ≫ e.inv) hxw
  have hrange : ∀ d : E.unop, a.unop.hom d ∈ f.range := by
    intro d
    have hd : g (a.unop.hom d) = h (c.unop.hom d) :=
      ConcreteCategory.congr_hom (congrArg Quiver.Hom.unop hgc) d
    obtain ⟨b, hb⟩ := hfgh (a.unop.hom d) ⟨c.unop.hom d, hd.symm⟩
    exact ⟨b, hb⟩
  let φ : E.unop →ₐ[R] A := (AlgEquiv.ofInjective f hf).symm.toAlgHom.comp
    (a.unop.hom.codRestrict f.range hrange)
  have hφ : f.comp φ = a.unop.hom := by
    apply AlgHom.ext
    intro d
    exact congrArg Subtype.val
      ((AlgEquiv.ofInjective f hf).apply_symm_apply ⟨a.unop.hom d, hrange d⟩)
  have hop : (CommAlgCat.ofHom f).op ≫ (CommAlgCat.ofHom φ).op = a := by
    apply Quiver.Hom.unop_inj
    change CommAlgCat.ofHom φ ≫ CommAlgCat.ofHom f = a.unop
    rw [← CommAlgCat.ofHom_comp, hφ]
    rfl
  refine ⟨(algSpec R).map (CommAlgCat.ofHom φ).op ≫ e.hom, ?_⟩
  rw [affineMap_apply, ← Category.assoc, ← Functor.map_comp, hop, ha, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end Lie

namespace IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  (M : IntegralModel R K G)

/-- `Y ∈ Lie(𝒢)` exactly when the `K[ε]`-point of `𝒢` corresponding to `Y` comes from an
`R[ε]`-point. -/
theorem mem_lieLattice_iff_exists_lieKernelMap (Y : GenericLie R G) :
    Y ∈ M.lieLattice ↔ ∃ X : lieKernel M.group (CommRingCat.of R),
      lieKernelMap M.group (Algebra.ofId R K) X = Additive.toMul (M.genericLieEquiv.symm Y) := by
  constructor
  · rintro ⟨X, rfl⟩
    refine ⟨Additive.toMul X, ?_⟩
    rw [lieMap_apply, LinearEquiv.symm_apply_apply]
    rfl
  · rintro ⟨X, hX⟩
    refine ⟨Additive.ofMul X, ?_⟩
    rw [lieMap_apply]
    have h : lieKernelMapLinear M.group (Algebra.ofId R K) (Additive.ofMul X) =
        M.genericLieEquiv.symm Y := by
      apply Additive.toMul.injective
      exact hX
    rw [h, LinearEquiv.apply_symm_apply]

/-- The `K[ε]`-point of `𝒢` attached to `Y ∈ Lie(G)`. -/
theorem genericLieEquiv_symm_val (Y : GenericLie R G) :
    (Additive.toMul (M.genericLieEquiv.symm Y)).val =
      Lie.affineBaseChangeEquiv R K M.group (DualNumber K)
        ((Additive.toMul (GenericLie.equiv R G Y)).val ≫ M.genericIso.inv.hom.hom) :=
  rfl

omit [IsDomain R] in
/-- The base change `R[ε] → K[ε]` of coefficients is injective. -/
theorem coefficientAlgMap_ofId_injective :
    Function.Injective (GeneralLinear.DualNumber.coefficientAlgMap
      (R := CommRingCat.of R) (Algebra.ofId R K)) := by
  intro a b hab
  have hK := IsFractionRing.injective R K
  apply TrivSqZeroExt.ext
  · exact hK (congrArg TrivSqZeroExt.fst hab)
  · exact hK (congrArg TrivSqZeroExt.snd hab)

variable (A L : Type u) [CommRing A] [IsDomain A] [Field L]
  [Algebra R A] [Algebra A L] [IsFractionRing A L]
  [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]

/-- If `W ∈ Lie(𝒢_A)` and `Y ∈ Lie(G)` have the same image in `Lie(G_L)`, then the
`K[ε]`-point of `𝒢` attached to `Y` and the `A[ε]`-point of `𝒢` attached to `W` have the same
image in `𝒢(L[ε])`. -/
theorem affineMap_genericLieEquiv_symm_eq (Y : GenericLie R G)
    (W : (M.baseChange A L).LieModule)
    (hW : (M.baseChange A L).lieMap W = GenericLie.baseChangeMap R A L G Y) :
    Lie.affineMap M.group
        ((GeneralLinear.DualNumber.coefficientAlgMap
          (R := CommRingCat.of K) (Algebra.ofId K L)).restrictScalars R)
        (Additive.toMul (M.genericLieEquiv.symm Y)).val =
      Lie.affineMap M.group
        ((GeneralLinear.DualNumber.coefficientAlgMap
          (R := CommRingCat.of A) (Algebra.ofId A L)).restrictScalars R)
        (Lie.affineBaseChangeEquiv R A M.group (DualNumber A) (Additive.toMul W).val) := by
  have hR : Lie.kernelBaseChangeEquiv K L G L
      (Additive.toMul (GenericLie.baseChangeMap R A L G Y)) =
        lieKernelMap G (Algebra.ofId K L) (Additive.toMul (GenericLie.equiv R G Y)) := by
    rw [GenericLie.baseChangeMap_apply]
    exact (Lie.kernelBaseChangeEquiv K L G L).apply_symm_apply _
  rw [← hW] at hR
  have hv := congrArg (fun z => Lie.affineBaseChangeEquiv R K M.group (DualNumber L)
    (z.val ≫ M.genericIso.inv.hom.hom)) hR
  change Lie.affineBaseChangeEquiv R K M.group (DualNumber L)
      (Lie.affineBaseChangeEquiv K L G (DualNumber L)
        ((Lie.affineBaseChangeEquiv A L
            ((GroupScheme.baseChange (Spec.algebraMap R A)).obj M.group) (DualNumber L)).symm
          (Lie.affineMap ((GroupScheme.baseChange (Spec.algebraMap R A)).obj M.group)
            (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId A L))
            (Additive.toMul W).val) ≫ (M.baseChange A L).genericIso.hom.hom.hom) ≫
        M.genericIso.inv.hom.hom) =
    Lie.affineBaseChangeEquiv R K M.group (DualNumber L)
      (Lie.affineMap G (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId K L))
        (Additive.toMul (GenericLie.equiv R G Y)).val ≫ M.genericIso.inv.hom.hom) at hv
  rw [M.affineBaseChangeEquiv_baseChangeGenericIso A L, MulEquiv.apply_symm_apply,
    Lie.affineBaseChangeEquiv_naturality] at hv
  refine Eq.trans ?_ hv.symm
  rw [genericLieEquiv_symm_val, ← Lie.affineBaseChangeEquiv_naturality]
  rfl

/-- **Descent of Lie lattices.** Assume that an element of `K` whose image in `L` lies in `A`
lies in `R`. If the base change `Y_L ∈ Lie(G_L)` of `Y ∈ Lie(G)` lies in `Lie(𝒢_A)`, then
`Y ∈ Lie(𝒢)`. -/
theorem mem_lieLattice_of_baseChangeMap_mem
    (hintersection : ∀ x : K,
      algebraMap K L x ∈ Set.range (algebraMap A L) → x ∈ Set.range (algebraMap R K))
    {Y : GenericLie R G}
    (hY : GenericLie.baseChangeMap R A L G Y ∈ (M.baseChange A L).lieLattice) :
    Y ∈ M.lieLattice := by
  obtain ⟨W, hW⟩ := hY
  have hE := M.affineMap_genericLieEquiv_symm_eq A L Y W hW
  have hfgh : ∀ t : DualNumber K,
      (GeneralLinear.DualNumber.coefficientAlgMap
          (R := CommRingCat.of K) (Algebra.ofId K L)).restrictScalars R t ∈
        Set.range ((GeneralLinear.DualNumber.coefficientAlgMap
          (R := CommRingCat.of A) (Algebra.ofId A L)).restrictScalars R) →
      t ∈ Set.range (GeneralLinear.DualNumber.coefficientAlgMap
          (R := CommRingCat.of R) (Algebra.ofId R K)) := by
    rintro t ⟨s, hs⟩
    have h1 : algebraMap A L s.fst = algebraMap K L t.fst := congrArg TrivSqZeroExt.fst hs
    have h2 : algebraMap A L s.snd = algebraMap K L t.snd := congrArg TrivSqZeroExt.snd hs
    obtain ⟨r₁, hr₁⟩ := hintersection t.fst ⟨s.fst, h1⟩
    obtain ⟨r₂, hr₂⟩ := hintersection t.snd ⟨s.snd, h2⟩
    exact ⟨(r₁, r₂), TrivSqZeroExt.ext hr₁ hr₂⟩
  obtain ⟨x', hx'⟩ := Lie.exists_affineMap_eq_of_affineMap_eq M.group
    (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R) (Algebra.ofId R K))
    (coefficientAlgMap_ofId_injective (R := R) (K := K)) _ _ hfgh hE
  have hker : Lie.reduction M.group x' = 1 := by
    have hinj := IsFractionRing.injective R K
    have hred : Lie.affineMap M.group (Algebra.ofId R K) (Lie.reduction M.group x') =
        Lie.reduction M.group (Additive.toMul (M.genericLieEquiv.symm Y)).val := by
      rw [← hx', Lie.reduction, Lie.reduction, ← Lie.affineMap_comp, ← Lie.affineMap_comp]
      rfl
    have hone : Lie.reduction M.group (Additive.toMul (M.genericLieEquiv.symm Y)).val = 1 :=
      (Additive.toMul (M.genericLieEquiv.symm Y)).property
    rw [hone, ← map_one (Lie.affineMap M.group (Algebra.ofId R K))] at hred
    exact Lie.affineMap_jointly_injective M.group (Algebra.ofId R K) (Algebra.ofId R K)
      (fun a b hab => hinj (congrArg Prod.fst hab)) hred hred
  rw [mem_lieLattice_iff_exists_lieKernelMap]
  exact ⟨⟨x', hker⟩, Subtype.ext hx'⟩

/-- **The Lie lattice is the intersection.** Under the intersection hypothesis, `Y ∈ Lie(𝒢)`
if and only if its base change lies in `Lie(𝒢_A)`. -/
theorem baseChangeMap_mem_lieLattice_iff
    (hintersection : ∀ x : K,
      algebraMap K L x ∈ Set.range (algebraMap A L) → x ∈ Set.range (algebraMap R K))
    (Y : GenericLie R G) :
    GenericLie.baseChangeMap R A L G Y ∈ (M.baseChange A L).lieLattice ↔ Y ∈ M.lieLattice :=
  ⟨M.mem_lieLattice_of_baseChangeMap_mem A L hintersection, M.baseChangeMap_mem_lieLattice A L⟩

/-- Under the intersection hypothesis, `Lie(𝒢)` is the inverse image of `Lie(𝒢_A)` under the
base change map `Lie(G) → Lie(G_L)`. -/
theorem lieLattice_eq_comap_baseChangeMap
    (hintersection : ∀ x : K,
      algebraMap K L x ∈ Set.range (algebraMap A L) → x ∈ Set.range (algebraMap R K)) :
    M.lieLattice.toAddSubgroup =
      (M.baseChange A L).lieLattice.toAddSubgroup.comap (GenericLie.baseChangeMap R A L G) := by
  ext Y
  exact (M.baseChangeMap_mem_lieLattice_iff A L hintersection Y).symm

end IntegralModel

/-- Proof of `IntegralModel.LieLatticeDescentStatement`. -/
theorem IntegralModel.lieLatticeDescent : IntegralModel.LieLatticeDescentStatement.{u} := by
  intro R K _ _ _ _ _ G _ M A L _ _ _ _ _ _ _ _ _ _ hintersection Y hY
  exact M.mem_lieLattice_of_baseChangeMap_mem A L hintersection hY

namespace IntegralModel

open Langlands.LocalGalois.Separable
open scoped ValuativeRel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

private local instance : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

/-- **Unramified descent of Lie lattices.** Let `F` be a nonarchimedean local field with
maximal unramified extension `K = inertiaFixedField F`, and `𝒢` a model of `G` over `𝒪[F]`.
Then `Y ∈ Lie(G)` lies in `Lie(𝒢)` if and only if its base change `Y_K ∈ Lie(G_K)` lies in
`Lie(𝒢_{𝒪_K})`. -/
theorem baseChangeMap_mem_lieLattice_baseChangeUnramified_iff (M : IntegralModel ↥𝒪[F] F G)
    (Y : GenericLie ↥𝒪[F] G) :
    GenericLie.baseChangeMap ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) G Y ∈
        M.baseChangeUnramified.lieLattice ↔ Y ∈ M.lieLattice :=
  M.baseChangeMap_mem_lieLattice_iff (fixedFieldIntegers F) (inertiaFixedField F)
    (fun x => (unramifiedIntegerRange_intersection x).mp) Y

end IntegralModel

end Langlands.GroupScheme
