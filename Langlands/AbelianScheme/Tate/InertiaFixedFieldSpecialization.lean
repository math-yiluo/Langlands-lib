import Batteries.Tactic.OpenPrivate
import Langlands.AbelianScheme.InertiaFixedFieldNeronPointComparison
import Langlands.AbelianScheme.Tate.InertiaFixedFieldMonodromy

/-! # Galois action on Tate specialization over the inertia fixed field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing ValuativeRel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open Langlands.LocalGalois Langlands.LocalGalois.SepClosed
open scoped CategoryTheory.MonObj Padic TensorProduct

namespace Langlands.AbelianScheme.NeronBaseChange

open Tate.PrimeAdic
open GroupScheme.Tate.PrimeAdic (rationalPointMap rationalPointMap_comp rationalPointMap_injective)

variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] [IsAlgClosed Ω]

local notation "V" => 𝒪[K]
local notation "E" => absoluteInertiaFixedField K Ω
local notation "W" => absoluteInertiaFixedFieldIntegers K Ω
local notation "β" => Spec.algebraMap V W
local notation "b" => Spec.algebraMap K E
local notation "t" => Spec.algebraMap E Ω
local notation "s" => t ≫ b
local notation "δ" => geometricSpecialPoint V

open private genericPointsComparison genericPointsComparison_left
  from Langlands.AbelianScheme.InertiaFixedFieldNeronPointComparison

omit [IsAlgClosed Ω] in
private theorem inertiaFixedFieldRestrictionOfPoints_equivariant
    {A : AbelianScheme (Spec (.of K))} (N : NeronModel V K A)
    (a : Over.mk s ⟶ Over.mk s) (a₀ : Over.mk β ⟶ Over.mk β)
    (h : a.left ≫ inertiaFixedFieldGeometricGenericPoint K Ω =
      inertiaFixedFieldGeometricGenericPoint K Ω ≫ a₀.left) :
    (precompPoints a A.toGrp).comp (inertiaFixedFieldRestrictionOfPoints K Ω N) =
      (inertiaFixedFieldRestrictionOfPoints K Ω N).comp (precompPoints a₀ N.group.toGrp) := by
  let e := genericPointsComparison K Ω N
  let baseGeneric := NeronModelInfra.specGenericFibreInclusion V K
  let j : Over.mk (s ≫ baseGeneric) ⟶ Over.mk β :=
    Over.homMk (inertiaFixedFieldGeometricGenericPoint K Ω)
      (inertiaFixedFieldGeometricGenericPoint_comp K Ω)
  have hr (x : Over.mk β ⟶ N.group.toGrp.X) :
      e (inertiaFixedFieldRestrictionOfPoints K Ω N x) = j ≫ x :=
    e.apply_symm_apply _
  have hn (y : Over.mk s ⟶ A.toGrp.X) : e (a ≫ y) = (Over.map baseGeneric).map a ≫ e y := by
    apply Over.OverMorphism.ext
    change (genericPointsComparison K Ω N (a ≫ y)).left =
      a.left ≫ (genericPointsComparison K Ω N y).left
    simp only [genericPointsComparison_left, Over.comp_left, Category.assoc]
  apply MonoidHom.ext
  intro x
  apply e.injective
  simp only [MonoidHom.comp_apply, precompPoints_apply, hn, hr]
  apply Over.OverMorphism.ext
  change a.left ≫ inertiaFixedFieldGeometricGenericPoint K Ω ≫ x.left =
    inertiaFixedFieldGeometricGenericPoint K Ω ≫ a₀.left ≫ x.left
  rw [← Category.assoc, ← Category.assoc, h]

omit [IsAlgClosed Ω] in
private theorem absoluteGenericPoint_eq : Spec.algebraMap K Ω ≫ 𝟙 _ = s :=
  (Category.comp_id _).trans (fieldGeometricPoint_comp K E Ω).symm

/-- The absolute Galois action at the geometric point written through the inertia fixed field. -/
abbrev absoluteGenericPointAction : Gal(Ω/K) →* FundamentalGroup s (geometricFiberFinite s) :=
  fieldPointGaloisActionAt (𝟙 _) (absoluteGenericPoint_eq K Ω) (geometricFiberFinite s)

private def genericSpecAut (σ : Gal(Ω/K)) : Spec (.of Ω) ≅ Spec (.of Ω) :=
  Scheme.Spec.mapIso σ.toRingEquiv.toCommRingCatIso.op

omit [IsAlgClosed Ω] in
private theorem genericSpecAut_comp (σ : Gal(Ω/K)) : (genericSpecAut K Ω σ).hom ≫ s = s := by
  rw [fieldGeometricPoint_comp K E Ω]
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ Spec.algebraMap K Ω =
    Spec.algebraMap K Ω
  rw [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f : K →+* Ω => Spec.map (CommRingCat.ofHom f)) (RingHom.ext σ.commutes)

/-- The absolute Galois automorphism of the geometric generic test scheme. -/
def inertiaFixedFieldGenericTestAut (σ : Gal(Ω/K)) : Over.mk s ≅ Over.mk s :=
  Over.isoMk (genericSpecAut K Ω σ) (genericSpecAut_comp K Ω σ)

private theorem fieldPointGaloisActionAt_eq_precomposition
    {F L : Type u} [Field F] [Field L] [Algebra F L] {S : Scheme.{u}}
    (j : Spec (.of F) ⟶ S) {x : Spec (.of L) ⟶ S} (hx : Spec.algebraMap F L ≫ j = x)
    (fs : ∀ Y : Cover S, Finite (Fiber x Y)) (σ : Gal(L/F))
    {a : Spec (.of L) ≅ Spec (.of L)} (ha : a.hom = Spec.map (CommRingCat.ofHom σ.toRingHom))
    (hax : a.hom ≫ x = x) :
    fieldPointGaloisActionAt j hx fs σ = pointPrecompositionAut (hs := fs) hax := by
  subst x
  exact fieldPointGaloisAction_eq_pointPrecompositionAut j fs σ ha hax

private theorem rationalMonodromy_fieldPointGaloisActionAt
    {F L : Type u} [Field F] [Field L] [Algebra F L] {S : Scheme.{u}}
    (j : Spec (.of F) ⟶ S) {x : Spec (.of L) ⟶ S} (hx : Spec.algebraMap F L ≫ j = x)
    (fs : ∀ Y : Cover S, Finite (Fiber x Y)) (B : AbelianScheme S)
    (p : ℕ) [Fact p.Prime] (hp : ∀ m : ℕ, IsUnit ((p ^ m : ℕ) : Γ(S, ⊤)))
    (σ : Gal(L/F)) {a : Spec (.of L) ≅ Spec (.of L)}
    (ha : a.hom = Spec.map (CommRingCat.ofHom σ.toRingHom)) (hax : a.hom ≫ x = x) :
    (rationalMonodromy x fs torsionFiniteEtale B p hp
      (fieldPointGaloisActionAt j hx fs σ)).toLinearMap =
      rationalPointMap p (precompPoints (Over.isoMk a hax).hom B.toGrp) := by
  rw [fieldPointGaloisActionAt_eq_precomposition j hx fs σ ha hax]
  exact rationalMonodromy_pointPrecompositionAut x fs torsionFiniteEtale B p hp hax

private theorem rationalPointMap_intertwines
    {S T : Scheme.{u}} {G : Grp (Over S)} [IsCommMonObj G.X]
    {B : AbelianScheme T} {s₀ : Over S} {t₀ : Over T}
    (p : ℕ) [Fact p.Prime] {f : (s₀ ⟶ G.X) →* (t₀ ⟶ B.toGrp.X)}
    {g : (s₀ ⟶ G.X) →* (s₀ ⟶ G.X)} {h : (t₀ ⟶ B.toGrp.X) →* (t₀ ⟶ B.toGrp.X)}
    {L : Module.End ℚ_[p] (Rational B t₀ p)}
    (hL : L = rationalPointMap p h) (hf : h.comp f = f.comp g) :
    L.comp (rationalPointMap p f) = (rationalPointMap p f).comp (rationalPointMap p g) := by
  rw [hL, ← rationalPointMap_comp, ← rationalPointMap_comp, hf]

private theorem rationalPointMap_fieldPointGaloisActionAt_comp
    {F L : Type u} [Field F] [Field L] [Algebra F L] {S T : Scheme.{u}}
    (j : Spec (.of F) ⟶ S) {x : Spec (.of L) ⟶ S} (hx : Spec.algebraMap F L ≫ j = x)
    (fs : ∀ Y : Cover S, Finite (Fiber x Y)) (B : AbelianScheme S)
    (p : ℕ) [Fact p.Prime] (hp : ∀ m : ℕ, IsUnit ((p ^ m : ℕ) : Γ(S, ⊤)))
    (σ : Gal(L/F)) {a : Spec (.of L) ≅ Spec (.of L)}
    (ha : a.hom = Spec.map (CommRingCat.ofHom σ.toRingHom)) (hax : a.hom ≫ x = x)
    {G : Grp (Over T)} [IsCommMonObj G.X] {T₀ : Over T}
    (f : (T₀ ⟶ G.X) →* (Over.mk x ⟶ B.toGrp.X)) (g : (T₀ ⟶ G.X) →* (T₀ ⟶ G.X))
    (h : (precompPoints (Over.isoMk a hax).hom B.toGrp).comp f = f.comp g) :
    (rationalMonodromy x fs torsionFiniteEtale B p hp
        (fieldPointGaloisActionAt j hx fs σ)).toLinearMap.comp (rationalPointMap p f) =
      (rationalPointMap p f).comp (rationalPointMap p g) :=
  rationalPointMap_intertwines (B := B) p
    (rationalMonodromy_fieldPointGaloisActionAt j hx fs B p hp σ ha hax) h

set_option maxHeartbeats 45000 in
/-- Restriction to the geometric generic fibre intertwines the action on integral sections
with absolute Galois monodromy. -/
theorem rationalPointMap_inertiaFixedFieldRestrictionOfPoints
    {A : AbelianScheme (Spec (.of K))} (N : NeronModel V K A) (ℓ : ℕ) [Fact ℓ.Prime]
    (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of K), ⊤))) (σ : Gal(Ω/K)) :
    (rationalMonodromy s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu
      (fieldPointGaloisActionAt (𝟙 _) (absoluteGenericPoint_eq K Ω) (geometricFiberFinite s) σ)).toLinearMap.comp
        (rationalPointMap ℓ (inertiaFixedFieldRestrictionOfPoints K Ω N)) =
      (rationalPointMap ℓ (inertiaFixedFieldRestrictionOfPoints K Ω N)).comp
        (rationalPointMap ℓ (precompPoints (inertiaFixedFieldIntegralTestAut K Ω σ).hom
          N.group.toGrp)) :=
  rationalPointMap_fieldPointGaloisActionAt_comp (𝟙 _) (absoluteGenericPoint_eq K Ω)
    (geometricFiberFinite s) A ℓ hu σ (a := genericSpecAut K Ω σ) rfl (genericSpecAut_comp K Ω σ)
    (inertiaFixedFieldRestrictionOfPoints K Ω N)
    (precompPoints (inertiaFixedFieldIntegralTestAut K Ω σ).hom N.group.toGrp)
    (inertiaFixedFieldRestrictionOfPoints_equivariant K Ω N
      (inertiaFixedFieldGenericTestAut K Ω σ).hom (inertiaFixedFieldIntegralTestAut K Ω σ).hom
      (inertiaFixedFieldGeometricGenericPoint_equivariant K Ω σ))

private theorem rationalBaseChange_eq_pointMap
    {S T : Scheme.{u}} (f : T ⟶ S) (G : Grp (Over S)) [IsCommMonObj G.X]
    (U : Over T) (p : ℕ) [Fact p.Prime] :
    (GroupScheme.Tate.PrimeAdic.rationalBaseChange f G U p).toLinearMap =
      rationalPointMap p (baseChangePointsEquiv f G U).toMonoidHom := by
  have h : (GroupScheme.Tate.PrimeAdic.integralBaseChange f G U p).toLinearMap =
      GroupScheme.Tate.PrimeAdic.pointMap p (baseChangePointsEquiv f G U).toMonoidHom := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext n
    rfl
  exact congrArg (fun m => m.baseChange ℚ_[p]) h

section Comparison

private local instance : IsDiscreteValuationRing W := (inertiaFixedFieldStrictTrait K Ω).1
private local instance : HenselianLocalRing W := (inertiaFixedFieldStrictTrait K Ω).2.1
private local instance : IsSepClosed (ResidueField W) := by
  let : IsAlgClosed (ResidueField W) := (inertiaFixedFieldStrictTrait K Ω).2.2.1.isAlgClosed
  infer_instance
private local instance : IsScalarTower V W E := IsScalarTower.of_algebraMap_eq' rfl

variable {A : AbelianScheme (Spec (.of K))} (ℓ : ℕ) [Fact ℓ.Prime]
  (hu : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of K), ⊤)))
  (hu' : ∀ m : ℕ, IsUnit ((ℓ ^ m : ℕ) : Γ(Spec (.of (absoluteInertiaFixedField K Ω)), ⊤)))

local notation "Aₑ" => Functor.obj (AbelianScheme.baseChange b) A
local notation "Nₑ[" N "]" => NeronModel.inertiaFixedFieldBaseChange K Ω N
local notation "q" => Tate.PrimeAdic.rationalBaseChange b A (Over.mk t) ℓ
local notation "r[" N "]" => rationalPointMap ℓ (inertiaFixedFieldRestrictionOfPoints K Ω N)
local notation "d[" N "]" => rationalPointMap ℓ (inertiaFixedFieldReductionOfPoints K Ω
  (NeronModel.group N))
local notation "eᵢ[" N "]" => inertiaFixedFieldIntegralPointsEquiv K Ω N
local notation "eₛ[" N "]" => inertiaFixedFieldSpecialPointsEquiv K Ω N
local notation "rₑ[" N "]" => rationalPointMap ℓ (NeronModel.geometricPointsHom (Nₑ[N]) t)
local notation "ρ" => rationalMonodromy s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu
local notation "ρₑ" => rationalMonodromy t (geometricFiberFinite t) torsionFiniteEtale Aₑ ℓ hu'

omit [IsAlgClosed Ω] in
private theorem restrictionOfPoints_compare (N : NeronModel V K A) :
    (r[N]).comp (rationalPointMap ℓ (eᵢ[N]).toMonoidHom) = (q).toLinearMap.comp (rₑ[N]) := by
  let f := (baseChangePointsEquiv b A.toGrp (Over.mk t)).toMonoidHom
  let g := (Nₑ[N]).geometricPointsHom t
  let i := (eᵢ[N]).toMonoidHom
  let j := inertiaFixedFieldRestrictionOfPoints K Ω N
  have hp : j.comp i = f.comp g :=
    MonoidHom.ext (inertiaFixedFieldRestrictionOfPoints_apply K Ω N)
  have hq : (q).toLinearMap = rationalPointMap ℓ f :=
    rationalBaseChange_eq_pointMap b A.toGrp (Over.mk t) ℓ
  have h := congrArg (fun k => k.comp (rationalPointMap ℓ g)) hq
  exact (rationalPointMap_comp ℓ i j).symm.trans
    ((congrArg (fun k => rationalPointMap ℓ k) hp).trans
      ((rationalPointMap_comp ℓ g f).trans h.symm))

omit [IsAlgClosed Ω] in
private theorem reductionOfPoints_compare (N : NeronModel V K A) :
    (d[N]).comp (rationalPointMap ℓ (eᵢ[N]).toMonoidHom) =
      (rationalPointMap ℓ (eₛ[N]).toMonoidHom).comp
        (rationalPointMap ℓ (Nₑ[N]).specialPointsHom) := by
  rw [← rationalPointMap_comp, ← rationalPointMap_comp]
  exact congrArg (fun f => rationalPointMap ℓ f)
    (MonoidHom.ext (inertiaFixedFieldReductionOfPoints_apply K Ω N))

private theorem bijective_rationalPointMap_of_equiv
    {S T : Scheme.{u}} {G : Grp (Over S)} [IsCommMonObj G.X] {H : Grp (Over T)}
    [IsCommMonObj H.X] {X : Over S} {Y : Over T}
    (p : ℕ) [Fact p.Prime] (f : (X ⟶ G.X) ≃* (Y ⟶ H.X)) :
    Function.Bijective (rationalPointMap p f.toMonoidHom) :=
  ⟨rationalPointMap_injective p f.injective,
    GroupScheme.Tate.PrimeAdic.rationalPointMap_surjective p f.injective Nat.one_pos
      (fun y => f.surjective (y ^ (1 : ℕ)))⟩

/-- The subspace fixed by absolute inertia at the generic point through the inertia fixed field. -/
abbrev inertiaFixedFieldInvariantTate :
    Submodule ℚ_[ℓ] (Rational A (Over.mk s) ℓ) :=
  LinearAlgebra.actionFixedSubmodule
    ((rationalMonodromyRepresentation s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu).comp
      (inertiaGenericPointAction K Ω))

theorem mem_inertiaFixedFieldInvariantTate (x : Rational A (Over.mk s) ℓ) :
    x ∈ inertiaFixedFieldInvariantTate K Ω (A := A) ℓ hu ↔
      ∀ τ : absoluteInertia K Ω, ρ (inertiaGenericPointAction K Ω τ) x = x := by
  simp only [inertiaFixedFieldInvariantTate, MonoidHom.comp_apply, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_coe, Module.End.one_apply, sub_eq_zero]
  rfl

private theorem baseChange_mem_inertiaFixedFieldInvariantTate (x : Rational Aₑ (Over.mk t) ℓ) :
    q x ∈ inertiaFixedFieldInvariantTate K Ω (A := A) ℓ hu ↔
      x ∈ rationalFixed t (geometricFiberFinite t) torsionFiniteEtale Aₑ ℓ hu' := by
  refine (mem_inertiaFixedFieldInvariantTate K Ω ℓ hu (q x)).trans
    (Iff.trans ?_ (mem_rationalFixed t (geometricFiberFinite t) torsionFiniteEtale Aₑ ℓ hu' x).symm)
  let φ := fundamentalGroupMap b t s rfl (geometricFiberFinite t) (geometricFiberFinite s)
  have hr : (inertiaGenericPointAction K Ω).range = φ.range :=
    inertiaGenericPointAction_range K Ω
  have he (g : FundamentalGroup t (geometricFiberFinite t)) :
      q (ρₑ g x) = ρ (φ g) (q x) :=
    rationalBaseChange_monodromy b t (geometricFiberFinite t) (geometricFiberFinite s)
      torsionFiniteEtale A ℓ hu hu' g x
  constructor
  · intro hx g
    have hg : φ g ∈ (inertiaGenericPointAction K Ω).range := hr.symm ▸ ⟨g, rfl⟩
    obtain ⟨τ, hτ⟩ := hg
    apply (q).injective
    rw [he g, ← hτ]
    exact hx τ
  · intro hx τ
    have hτ : inertiaGenericPointAction K Ω τ ∈ φ.range := hr ▸ ⟨τ, rfl⟩
    obtain ⟨g, hg⟩ := hτ
    rw [← hg, ← he g, hx g]

include hu' in
/-- The image of restriction on rational Tate modules is the absolute-inertia fixed subspace. -/
theorem range_inertiaFixedFieldRestrictionOfPoints (N : NeronModel V K A) :
    LinearMap.range r[N] = inertiaFixedFieldInvariantTate K Ω (A := A) ℓ hu := by
  have hr : LinearMap.range rₑ[N] = rationalFixed t (geometricFiberFinite t) torsionFiniteEtale Aₑ ℓ hu' :=
    range_rationalPointMap_eq_rationalFixed ((Nₑ[N]).geometricPointsHom_injective t)
      ((Nₑ[N]).levelMonodromy_fixed_iff_exists t ℓ hu')
  have he (w) := LinearMap.congr_fun (restrictionOfPoints_compare K Ω ℓ N) w
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨w, rfl⟩ := (bijective_rationalPointMap_of_equiv ℓ (eᵢ[N])).2 w
    rw [← LinearMap.comp_apply, restrictionOfPoints_compare, LinearMap.comp_apply]
    exact (baseChange_mem_inertiaFixedFieldInvariantTate K Ω ℓ hu hu' _).2 (hr ▸ ⟨w, rfl⟩)
  · intro hx
    obtain ⟨x, rfl⟩ := (q).surjective x
    obtain ⟨w, rfl⟩ := hr.symm ▸ (baseChange_mem_inertiaFixedFieldInvariantTate K Ω ℓ hu hu' x).1 hx
    exact ⟨rationalPointMap ℓ (eᵢ[N]).toMonoidHom w, he w⟩

omit [IsAlgClosed Ω] in
private theorem injective_inertiaFixedFieldRestrictionOfPoints (N : NeronModel V K A) :
    Function.Injective r[N] := by
  intro x y h
  let f := rationalPointMap ℓ (eᵢ[N]).toMonoidHom
  obtain ⟨x, rfl⟩ := (bijective_rationalPointMap_of_equiv ℓ (eᵢ[N])).2 x
  obtain ⟨y, rfl⟩ := (bijective_rationalPointMap_of_equiv ℓ (eᵢ[N])).2 y
  change r[N] (f x) = r[N] (f y) at h
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, restrictionOfPoints_compare] at h
  exact congrArg f (rationalPointMap_injective ℓ ((Nₑ[N]).geometricPointsHom_injective t)
    ((q).injective h))

omit [IsAlgClosed Ω] in
private theorem bijective_inertiaFixedFieldReductionOfPoints (N : NeronModel V K A)
    (hℓ : IsUnit (ℓ : W)) : Function.Bijective d[N] := by
  let e := (Nₑ[N]).specialTateEquiv ℓ hℓ
  let f := rationalPointMap ℓ (eᵢ[N]).toMonoidHom
  let g := rationalPointMap ℓ (eₛ[N]).toMonoidHom
  have hf : Function.Bijective f := bijective_rationalPointMap_of_equiv ℓ (eᵢ[N])
  have hg : Function.Bijective g := bijective_rationalPointMap_of_equiv ℓ (eₛ[N])
  apply (Function.Bijective.of_comp_iff (d[N]) hf).1
  have h : (d[N]) ∘ f = g ∘ e := by
    funext w
    exact LinearMap.congr_fun (reductionOfPoints_compare K Ω ℓ N) w
  rw [h]
  exact hg.comp e.bijective

/-- Inverse to restriction of integral Tate vectors onto the inertia fixed subspace. -/
def inertiaFixedFieldIntegralTateEquiv (N : NeronModel V K A) :
    inertiaFixedFieldInvariantTate K Ω (A := A) ℓ hu ≃ₗ[ℚ_[ℓ]]
      GroupScheme.Tate.PrimeAdic.Rational N.group.toGrp (Over.mk β) ℓ :=
  ((LinearEquiv.ofInjective (r[N]) (injective_inertiaFixedFieldRestrictionOfPoints K Ω ℓ N)).trans
    (LinearEquiv.ofEq _ _ (range_inertiaFixedFieldRestrictionOfPoints K Ω ℓ hu hu' N))).symm

theorem inertiaFixedFieldIntegralTateEquiv_symm_val (N : NeronModel V K A)
    (w : GroupScheme.Tate.PrimeAdic.Rational N.group.toGrp (Over.mk β) ℓ) :
    ((inertiaFixedFieldIntegralTateEquiv K Ω ℓ hu hu' N).symm w).val = (r[N]) w := rfl

/-- Specialization of inertia-invariant rational Tate vectors to the original model at the
geometric residue point. -/
def inertiaFixedFieldSpecializationEquiv (N : NeronModel V K A) (hℓ : IsUnit (ℓ : W)) :
    inertiaFixedFieldInvariantTate K Ω (A := A) ℓ hu ≃ₗ[ℚ_[ℓ]]
      GroupScheme.Tate.PrimeAdic.Rational N.group.toGrp (Over.mk δ) ℓ :=
  (inertiaFixedFieldIntegralTateEquiv K Ω ℓ hu hu' N).trans
    (LinearEquiv.ofBijective (d[N]) (bijective_inertiaFixedFieldReductionOfPoints K Ω ℓ N hℓ))

/-- On the restriction of a Tate vector of the strict model, specialization is its
strict-model reduction, read at the geometric residue point of the original trait. -/
theorem inertiaFixedFieldSpecializationEquiv_on_restriction (N : NeronModel V K A)
    (hℓ : IsUnit (ℓ : W))
    (w : GroupScheme.Tate.PrimeAdic.Rational (Nₑ[N]).group.toGrp (Over.mk (𝟙 _)) ℓ) :
    inertiaFixedFieldSpecializationEquiv K Ω ℓ hu hu' N hℓ
      ((inertiaFixedFieldIntegralTateEquiv K Ω ℓ hu hu' N).symm
        (rationalPointMap ℓ (eᵢ[N]).toMonoidHom w)) =
      rationalPointMap ℓ (eₛ[N]).toMonoidHom ((Nₑ[N]).specialTateEquiv ℓ hℓ w) := by
  change (d[N]) ((inertiaFixedFieldIntegralTateEquiv K Ω ℓ hu hu' N)
    ((inertiaFixedFieldIntegralTateEquiv K Ω ℓ hu hu' N).symm _)) = _
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (reductionOfPoints_compare K Ω ℓ N) w

set_option maxHeartbeats 35000 in
/-- An absolute Galois translate of an inertia-invariant vector specializes to the residue
translate of its specialization. -/
theorem inertiaFixedFieldSpecializationEquiv_equivariant (N : NeronModel V K A)
    (hℓ : IsUnit (ℓ : W)) (σ : Gal(Ω/K))
    (x : inertiaFixedFieldInvariantTate K Ω (A := A) ℓ hu) :
    ∃ y : inertiaFixedFieldInvariantTate K Ω (A := A) ℓ hu,
      y.val = ρ (fieldPointGaloisActionAt (𝟙 _) (absoluteGenericPoint_eq K Ω)
        (geometricFiberFinite s) σ) x.val ∧
      inertiaFixedFieldSpecializationEquiv K Ω ℓ hu hu' N hℓ y =
        rationalPointMap ℓ (precompPoints (inertiaFixedFieldSpecialTestAut K Ω σ).hom
          N.group.toGrp) (inertiaFixedFieldSpecializationEquiv K Ω ℓ hu hu' N hℓ x) := by
  let e := inertiaFixedFieldIntegralTateEquiv K Ω ℓ hu hu' N
  let g := rationalPointMap ℓ (precompPoints (inertiaFixedFieldIntegralTestAut K Ω σ).hom
    N.group.toGrp)
  have hx : (r[N]) (e x) = x.val :=
    (inertiaFixedFieldIntegralTateEquiv_symm_val K Ω ℓ hu hu' N (e x)).symm.trans
      (congrArg Subtype.val (e.symm_apply_apply x))
  have hr := LinearMap.congr_fun (rationalPointMap_inertiaFixedFieldRestrictionOfPoints
    K Ω N ℓ hu σ) (e x)
  have hd := LinearMap.congr_fun (rationalPointMap_inertiaFixedFieldReductionOfPoints
    K Ω N.group σ ℓ) (e x)
  refine ⟨e.symm (g (e x)), ?_, ?_⟩
  · rw [inertiaFixedFieldIntegralTateEquiv_symm_val]
    exact hr.symm.trans (congrArg (fun w => ρ (fieldPointGaloisActionAt (𝟙 _)
      (absoluteGenericPoint_eq K Ω) (geometricFiberFinite s) σ) w) hx)
  · change (d[N]) (e (e.symm (g (e x)))) = _
    rw [e.apply_symm_apply]
    exact hd.symm

end Comparison

end Langlands.AbelianScheme.NeronBaseChange
