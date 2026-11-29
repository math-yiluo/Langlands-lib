import Langlands.Correspondence.Laumon.EndFieldBaseChange

/-!
# Reduction of the tame comparison for the punctured line

This module proves the clauses of `TamePuncturedLineEquivalenceStatement` (Laumon (1987),
Lemme (2.2.2.1), p. 157) which follow from the fibre computations of
`Langlands.Correspondence.Laumon.TameCoverFibres`, and reduces the remaining clause (surjectivity
modulo the tame kernel) to two statements about the Kummer covers and the constant covers:

* clause 1: the local monodromy of `σ` acts trivially on the covers tame at `0` and `∞` if and only
  if `σ` lies in the wild inertia (`gmLocalMonodromy_mem_coverKernel_of_mem_endWildInertia`,
  `mem_endWildInertia_of_gmLocalMonodromy_mem_coverKernel`); the inverse direction tests `σ` on the
  constant covers attached to the constants and on the Kummer covers attached to the roots of `t`;
* clause 4 from clause 2 (`mem_fixingSubgroup_of_mem_gmGeometricSubgroup`): a geometric element acts
  trivially on the constant covers (`smul_eq_self_constantCover_of_mem_ker`);
* `tamePuncturedLineEquivalence_of`: the statement follows from (A) the kernel of the action on the
  Kummer and constant covers (`IsKummerOrConstantCover`) acts trivially on the covers tame at `0`
  and `∞`, and (B) every element agrees with a local monodromy on the Kummer and constant covers.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial Limits

namespace Langlands.Henniart.Laumon

section SimpleExtension

/-- For `c` integral over a perfect field `F` in a field `E`, the subfield `F(c)`, as a finite étale
`F`-algebra with its inclusion into `E`, contains `c`. -/
theorem exists_finiteEtaleAlgebra_of_isIntegral {F E : Type u} [Field F] [PerfectField F]
    [Field E] [Algebra F E] (c : E) (hc : IsIntegral F c) :
    ∃ (A : Scheme.FiniteEtale.FiniteEtaleAlgebra F) (ι : A.1 →ₐ[F] E) (a : A.1), ι a = c := by
  let L := IntermediateField.adjoin F {c}
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hc
  exact ⟨⟨CommAlgCat.of F L, inferInstance,
      ⟨Algebra.FormallyEtale.of_isSeparable F L,
        Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩⟩,
    L.val, ⟨c, IntermediateField.mem_adjoin_simple_self F c⟩, rfl⟩

end SimpleExtension

variable (k : Type u) [Field k]

/-- A cover tame at `0` and at `∞` is tame at every end. -/
theorem isTameCoverAt_of_zero_of_infinity {E : (gmOpen k : Scheme.{u}).FiniteEtale}
    (h0 : IsTameCoverAt k .zero E) (h1 : IsTameCoverAt k .infinity E) (e : FourierEnd) :
    IsTameCoverAt k e E := by
  cases e
  · exact h0
  · exact h1
  · exact h0
  · exact h1

/-- **Clause 1, wild inertia acts trivially on the tame covers.** -/
theorem gmLocalMonodromy_mem_coverKernel_of_mem_endWildInertia (e : FourierEnd)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : σ ∈ endWildInertia k) :
    gmLocalMonodromy k e σ ∈ coverKernel (gmEndPoint k e)
      (fun E => IsTameCoverAt k .zero E ∧ IsTameCoverAt k .infinity E) :=
  fun _ hE x => isTameCoverAt_of_zero_of_infinity k hE.1 hE.2 e σ hσ x

/-- For a constant `c` over a perfect field, there are a finite étale `k`-algebra `A` (the field
`k(c)`) and a point of the fibre at the end `e` of the constant cover attached to `A` which the
local monodromy of `σ` fixes only if `σ` fixes `c`. -/
theorem exists_constantCover_fiber_of_mem_endConstants [PerfectField k] (e : FourierEnd)
    (c : endGenericClosure k) (hc : c ∈ endConstants k) :
    ∃ (A : Scheme.FiniteEtale.FiniteEtaleAlgebra k)
      (x : (Scheme.FiniteEtale.fiber (gmEndPoint k e)).obj
        (Scheme.FiniteEtale.constantCover (gmStructure k) A)),
      ∀ σ : Gal(endGenericClosure k/endField k), gmLocalMonodromy k e σ • x = x → σ c = c := by
  let _ : Algebra k (endGenericClosure k) := endClosureConstantAlgebra k
  obtain ⟨A, ι, a, ha⟩ := exists_finiteEtaleAlgebra_of_isIntegral (F := k) c hc
  let φ : A.1 →+* AlgebraicClosure (endGenericClosure k) := (endClosureInclusion k).comp ι
  have hφ : φ.comp (algebraMap k A.1) =
      Scheme.FiniteEtale.baseRingHom (gmStructure k) (gmEndPoint k e) := by
    rw [baseRingHom_gmEndPoint, endPointConstantHom_eq, RingHom.comp_assoc, ι.comp_algebraMap]
    rfl
  refine ⟨A, (Scheme.FiniteEtale.fiberConstantCoverEquiv (gmStructure k) (gmEndPoint k e) A).symm
    ⟨φ, hφ⟩, fun σ hσ => ?_⟩
  have h := congrArg (fun y => (Scheme.FiniteEtale.fiberConstantCoverEquiv (gmStructure k)
    (gmEndPoint k e) A y).1 a) hσ
  simp only [fiberConstantCoverEquiv_gmLocalMonodromy_smul, Equiv.apply_symm_apply] at h
  change fieldGaloisLift (endField k) (endGenericClosure k) σ (endClosureInclusion k (ι a)) =
    endClosureInclusion k (ι a) at h
  rw [ha, endClosureInclusion, fieldGaloisLift_algebraMap] at h
  exact (endClosureInclusion k).injective h

/-- **Clause 1, the inverse image of the tame kernel is the wild inertia.** Over a perfect field,
if the local monodromy of `σ` acts trivially on every cover tame at `0` and `∞`, then `σ` fixes the
constants (through the constant covers) and the roots of `t` of order prime to the characteristic
(through the Kummer covers), hence the tame closure. -/
theorem mem_endWildInertia_of_gmLocalMonodromy_mem_coverKernel [PerfectField k] (e : FourierEnd)
    (σ : Gal(endGenericClosure k/endField k))
    (hσ : gmLocalMonodromy k e σ ∈ coverKernel (gmEndPoint k e)
      (fun E => IsTameCoverAt k .zero E ∧ IsTameCoverAt k .infinity E)) :
    σ ∈ endWildInertia k := by
  rw [endWildInertia, IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  refine AlgEquiv.eq_self_of_mem_adjoin σ ?_ hz
  rintro y (hy | ⟨N, hN, hpN, hyN⟩)
  · obtain ⟨A, x, hx⟩ := exists_constantCover_fiber_of_mem_endConstants k e y hy
    exact hx σ (hσ _ ⟨isTameCoverAt_constantCover k .zero A,
      isTameCoverAt_constantCover k .infinity A⟩ x)
  · have : NeZero N := ⟨hN.ne'⟩
    set ε := e.coordinateExponent with hε
    have hεε : ε * ε = 1 := FourierEnd.coordinateExponent_mul_self e
    have h1 : (y ^ ε) ^ N = algebraMap (endField k) (endGenericClosure k) (endLineCoordinate k e) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hyN, endLineCoordinate,
        map_zpow₀]
      rfl
    have hw : endClosureInclusion k (y ^ ε) ^ N =
        algebraMap (endField k) (AlgebraicClosure (endGenericClosure k)) (endLineCoordinate k e) := by
      rw [← map_pow, h1, algebraMap_algebraicClosure_eq (endField k) (endGenericClosure k)]
      rfl
    obtain ⟨x, hx⟩ := exists_gmKummerRoot_eq k e N hpN _ hw
    have h := hσ _ ⟨isTameCoverAt_gmKummerCover k .zero N hpN,
      isTameCoverAt_gmKummerCover k .infinity N hpN⟩ x
    have h2 := congrArg (gmKummerRoot k e N hpN) h
    rw [gmKummerRoot_smul, hx, endClosureInclusion, fieldGaloisLift_algebraMap] at h2
    have h3 : σ (y ^ ε) = y ^ ε := (endClosureInclusion k).injective h2
    have hyy : (y ^ ε) ^ ε = y := by rw [← zpow_mul, hεε, zpow_one]
    calc σ y = σ ((y ^ ε) ^ ε) := by rw [hyy]
      _ = σ (y ^ ε) ^ ε := map_zpow₀ σ _ _
      _ = y := by rw [h3, hyy]

section Pullback

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)

/-- An element of the kernel of `pullbackPathHom f s` acts trivially on the fibres at `s` of the
base changes along `f`. -/
theorem smul_eq_self_of_mem_ker_pullbackPathHom (g : Aut (Scheme.FiniteEtale.fiber s))
    (hg : g ∈ (Scheme.FiniteEtale.pullbackPathHom f s).ker) (P : Y.FiniteEtale)
    (z : (Scheme.FiniteEtale.fiber s).obj ((Scheme.FiniteEtale.pullback f).obj P)) :
    g • z = z := by
  rw [MonoidHom.mem_ker] at hg
  have hinv (w : (Scheme.FiniteEtale.fiber s).obj ((Scheme.FiniteEtale.pullback f).obj P)) :
      (Scheme.FiniteEtale.pullbackFiberIso f s).inv.app P
        ((Scheme.FiniteEtale.pullbackFiberIso f s).hom.app P w) = w :=
    ConcreteCategory.congr_hom ((Scheme.FiniteEtale.pullbackFiberIso f s).hom_inv_id_app P) w
  have h := congrArg (fun a : Aut (Scheme.FiniteEtale.fiber (s ≫ f)) =>
    a.asIso.hom.app P ((Scheme.FiniteEtale.pullbackFiberIso f s).hom.app P z)) hg
  change (Scheme.FiniteEtale.pullbackFiberIso f s).hom.app P (g.asIso.hom.app _
    ((Scheme.FiniteEtale.pullbackFiberIso f s).inv.app P
      ((Scheme.FiniteEtale.pullbackFiberIso f s).hom.app P z))) =
    (Scheme.FiniteEtale.pullbackFiberIso f s).hom.app P z at h
  rw [hinv] at h
  have h' := congrArg ((Scheme.FiniteEtale.pullbackFiberIso f s).inv.app P) h
  rw [hinv, hinv] at h'
  exact h'

end Pullback

section ConstantCoverPullback

variable {k₀ : Type u} [Field k₀] {X : Scheme.{u}} (p : X ⟶ Spec (.of k₀))

/-- The finite étale `k₀`-scheme `Spec A` of a finite étale `k₀`-algebra. -/
def specFiniteEtale (A : Scheme.FiniteEtale.FiniteEtaleAlgebra k₀) : (Spec (.of k₀)).FiniteEtale :=
  ⟨MorphismProperty.Over.mk ⊤ A.specHom inferInstance, inferInstanceAs (IsFinite A.specHom)⟩

/-- The constant cover `X ×_{k₀} Spec A` maps to the base change of `Spec A` along `p`, by
exchanging the factors of the fibre product. -/
def constantCoverToPullback (A : Scheme.FiniteEtale.FiniteEtaleAlgebra k₀) :
    Scheme.FiniteEtale.constantCover p A ⟶
      (Scheme.FiniteEtale.pullback p).obj (specFiniteEtale A) :=
  ObjectProperty.homMk (MorphismProperty.Over.homMk
    (pullback.lift (pullback.snd p A.specHom) (pullback.fst p A.specHom)
      pullback.condition.symm)
    (pullback.lift_snd _ _ _))

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)

/-- The map of fibres induced by `constantCoverToPullback` is injective. -/
theorem fiber_map_constantCoverToPullback_injective
    (A : Scheme.FiniteEtale.FiniteEtaleAlgebra k₀) :
    Function.Injective ((Scheme.FiniteEtale.fiber s).map (constantCoverToPullback p A)) := by
  intro x y h
  have h' := congrArg (fun z => z.left) h
  simp only [Scheme.FiniteEtale.fiber_map_left] at h'
  apply Scheme.FiniteEtale.fiber_ext
  apply pullback.hom_ext
  · have := congrArg (· ≫ pullback.snd A.specHom p) h'
    change (x.left ≫ pullback.lift (pullback.snd p A.specHom) (pullback.fst p A.specHom)
        pullback.condition.symm) ≫ _ = (y.left ≫ pullback.lift (pullback.snd p A.specHom)
        (pullback.fst p A.specHom) pullback.condition.symm) ≫ _ at this
    exact (congrArg (x.left ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
      ((Category.assoc _ _ _).symm.trans (this.trans ((Category.assoc _ _ _).trans
        (congrArg (y.left ≫ ·) (pullback.lift_snd _ _ _)))))
  · have := congrArg (· ≫ pullback.fst A.specHom p) h'
    change (x.left ≫ pullback.lift (pullback.snd p A.specHom) (pullback.fst p A.specHom)
        pullback.condition.symm) ≫ _ = (y.left ≫ pullback.lift (pullback.snd p A.specHom)
        (pullback.fst p A.specHom) pullback.condition.symm) ≫ _ at this
    exact (congrArg (x.left ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
      ((Category.assoc _ _ _).symm.trans (this.trans ((Category.assoc _ _ _).trans
        (congrArg (y.left ≫ ·) (pullback.lift_fst _ _ _)))))

/-- An element of the geometric part of the fundamental group acts trivially on the fibres of the
constant covers. -/
theorem smul_eq_self_constantCover_of_mem_ker (g : Aut (Scheme.FiniteEtale.fiber s))
    (hg : g ∈ (Scheme.FiniteEtale.pullbackPathHom p s).ker)
    (A : Scheme.FiniteEtale.FiniteEtaleAlgebra k₀)
    (x : (Scheme.FiniteEtale.fiber s).obj (Scheme.FiniteEtale.constantCover p A)) :
    g • x = x := by
  apply fiber_map_constantCoverToPullback_injective p s A
  rw [← PreGaloisCategory.mulAction_naturality]
  exact smul_eq_self_of_mem_ker_pullbackPathHom p s g hg _ _

end ConstantCoverPullback

/-- **Clause 4, inertia.** Over a perfect field, if `g` is geometric and `g⁻¹ ρ(σ)` acts
trivially on the covers tame at `0` and `∞`, then `σ` fixes the constants, hence the maximal
unramified subextension. -/
theorem mem_fixingSubgroup_of_mem_gmGeometricSubgroup [PerfectField k] (e : FourierEnd)
    (g : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e)))
    (hg : g ∈ gmGeometricSubgroup k (gmEndPoint k e)) (σ : Gal(endGenericClosure k/endField k))
    (hσ : g⁻¹ * gmLocalMonodromy k e σ ∈ coverKernel (gmEndPoint k e)
      (fun E => IsTameCoverAt k .zero E ∧ IsTameCoverAt k .infinity E)) :
    σ ∈ (endUnramifiedField k).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  refine AlgEquiv.eq_self_of_mem_adjoin σ (fun c hc => ?_) hz
  obtain ⟨A, y, hy⟩ := exists_constantCover_fiber_of_mem_endConstants k e c hc
  apply hy σ
  have h1 := hσ _ ⟨isTameCoverAt_constantCover k .zero A,
    isTameCoverAt_constantCover k .infinity A⟩ y
  have h2 : g • y = y := smul_eq_self_constantCover_of_mem_ker (gmStructure k) _ g hg A y
  rw [mul_smul, inv_smul_eq_iff] at h1
  rw [h1, h2]

/-- The covers of `𝔾_m` through which the tame fundamental group is computed: the Kummer covers
`u ^ n = x`, `n ≥ 1` prime to the characteristic, and the constant covers `𝔾_m ×_k Spec A`. -/
def IsKummerOrConstantCover (E : (gmOpen k : Scheme.{u}).FiniteEtale) : Prop :=
  (∃ (n : ℕ) (_ : NeZero n) (hn : ¬ ringChar k ∣ n), E = gmKummerCover k n hn) ∨
    ∃ A : Scheme.FiniteEtale.FiniteEtaleAlgebra k,
      E = Scheme.FiniteEtale.constantCover (gmStructure k) A

/-- **Reduction of the tame comparison** (Laumon, Lemme (2.2.2.1)). The statement follows from
two inputs on finite fields: (A) an element of `π₁(𝔾_m)` acting trivially on the Kummer and
constant covers acts trivially on every cover tame at `0` and `∞`; (B) every element of `π₁(𝔾_m)`
agrees on the Kummer and constant covers with the local monodromy of some `σ`. -/
theorem tamePuncturedLineEquivalence_of
    (hA : ∀ (k : Type u) [Field k] [Finite k] (e : FourierEnd),
      coverKernel (gmEndPoint k e) (IsKummerOrConstantCover k) ≤
        coverKernel (gmEndPoint k e)
          (fun E => IsTameCoverAt k .zero E ∧ IsTameCoverAt k .infinity E))
    (hB : ∀ (k : Type u) [Field k] [Finite k] (e : FourierEnd)
      (g : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e))), ∃ σ,
        g⁻¹ * gmLocalMonodromy k e σ ∈ coverKernel (gmEndPoint k e) (IsKummerOrConstantCover k)) :
    TamePuncturedLineEquivalenceStatement.{u} := by
  intro k _ _ e
  have hclause2 : ∀ g : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e)), ∃ σ,
      g⁻¹ * gmLocalMonodromy k e σ ∈ coverKernel (gmEndPoint k e)
        (fun E => IsTameCoverAt k .zero E ∧ IsTameCoverAt k .infinity E) := fun g => by
    obtain ⟨σ, hσ⟩ := hB k e g
    exact ⟨σ, hA k e hσ⟩
  refine ⟨fun σ => ⟨mem_endWildInertia_of_gmLocalMonodromy_mem_coverKernel k e σ,
      gmLocalMonodromy_mem_coverKernel_of_mem_endWildInertia k e σ⟩, hclause2,
    fun σ hσ => gmLocalMonodromy_mem_gmGeometricSubgroup_of_mem_fixingSubgroup k e σ hσ,
    fun g hg => ?_⟩
  obtain ⟨σ, hσ⟩ := hclause2 g
  exact ⟨σ, mem_fixingSubgroup_of_mem_gmGeometricSubgroup k e g hg σ hσ, hσ⟩

end Langlands.Henniart.Laumon
