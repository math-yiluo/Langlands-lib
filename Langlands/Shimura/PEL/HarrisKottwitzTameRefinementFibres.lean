import Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentability
import Langlands.AbelianScheme.Tate.AdelicScalarTopology

/-! # Geometric fibres of tame level refinements -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p} {S : Scheme.{0}} [IsLocallyNoetherian S]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}

local notation "G" => TameGroup D p
local notation "R" => Global.PrimeToFiniteAdeles p
local notation "V" => R ⊗[ℚ] A

variable {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    (η : X.AwayLevel hAway compatibility W) (f : U ⟶ W) (a : HarrisGeometricPoint S)

/-- The orbits at `U` that map to the specified coarse orbit at a geometric point. -/
abbrev TameRefinementFibre :=
  {q : TameOrbit U (X.AwayTate a) // TameOrbit.translate f q = η.orbit a}

namespace TameRefinementFibre

variable {η f a}

private def pointValue (g : G) : V := g.unop.val.1

private theorem pointValue_injective : Function.Injective (pointValue (D := D) (p := p)) := by
  let : IsSimpleRing A := D.simple
  let : Module.Free ℚ R := Module.Free.of_divisionRing ℚ R
  let : Module.Flat ℚ R := Module.Flat.of_free
  have hinj : Function.Injective (algebraMap R V) :=
    Algebra.TensorProduct.includeLeft_injective (S := R) (algebraMap ℚ A).injective
  intro g k hv
  apply MulOpposite.unop_injective
  exact (D.rationalInvolution.baseChange R).underlyingUnit_injective hinj (Units.ext hv)

private theorem continuous_pointValue :
    let : TopologicalSpace V := moduleTopology R V
    Continuous (pointValue (D := D) (p := p)) := by
  let : TopologicalSpace V := moduleTopology R V
  exact Units.continuous_val.comp
    (continuous_fst.comp (continuous_subtype_val.comp MulOpposite.continuous_unop))

variable (η f a)

/-- The finite étale path transports a fine orbit over the transported coarse orbit. -/
def transport {b : HarrisGeometricPoint S}
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers)
    (q : TameRefinementFibre η f a) : TameRefinementFibre η f b :=
  ⟨TameOrbit.postcomp (X.awayPath γ) q.val, by
    rw [← TameOrbit.postcomp_translate, q.property, η.transport γ]⟩

@[simp] theorem transport_refl (q : TameRefinementFibre η f a) :
    transport η f a (Iso.refl _) q = q := by
  apply Subtype.ext
  have he : (X.awayPath (Iso.refl (fiberFunctor a.hom a.finiteFibers)) :
      X.AwayTate a → X.AwayTate a) = id := by
    funext x
    exact Tate.rationalTransport_refl torsionFiniteEtale X.abelian _ (awayIndex_isUnit s) x
  change TameOrbit.postcomp _ q.val = q.val
  rw [he, TameOrbit.postcomp_id]

theorem transport_trans {b c : HarrisGeometricPoint S}
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers)
    (δ : fiberFunctor b.hom b.finiteFibers ≅ fiberFunctor c.hom c.finiteFibers)
    (q : TameRefinementFibre η f a) :
    transport η f a (γ ≪≫ δ) q = transport η f b δ (transport η f a γ q) := by
  apply Subtype.ext
  change TameOrbit.postcomp (X.awayPath (γ ≪≫ δ)) q.val =
    TameOrbit.postcomp (X.awayPath δ) (TameOrbit.postcomp (X.awayPath γ) q.val)
  rw [TameOrbit.postcomp_comp]
  congr 1
  funext x
  exact Tate.rationalTransport_trans torsionFiniteEtale X.abelian _ (awayIndex_isUnit s) γ δ x

instance : MulAction (FundamentalGroup a.hom a.finiteFibers) (TameRefinementFibre η f a) where
  smul g := transport η f a g.asIso
  one_smul := transport_refl η f a
  mul_smul g k q := transport_trans η f a k.asIso g.asIso q

private theorem frame_right_injective (e : X.AwayFrame hAway compatibility a) :
    letI := precomposition (D := D) (p := p) (X.AwayTate a)
    Function.Injective (right (fun x => e.1 x) : G → V → X.AwayTate a) := by
  let := precomposition (D := D) (p := p) (X.AwayTate a)
  intro g k he
  apply pointValue_injective
  have h := congrFun he 1
  change e.1 (1 * pointValue g) = e.1 (1 * pointValue k) at h
  exact e.1.injective (by simpa only [one_mul] using h)

private def frameRight (e : X.AwayFrame hAway compatibility a) (g : G) :
    X.AwayFrame hAway compatibility a := by
  let := scalarExtensionAlgebraModule A A R
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk a.hom) hAway X.rationalAction
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  let := TateTwist.Divisibility.primeToFiniteAdeleModule Γ((Over.mk a.hom).left, ⊤) hAway
  exact FormIso.precomp e (ScalarExtensionSimilitudePoints.toSimilitudes
    (D.harrisPrimeToScalarExtensionContinuousEquiv (D.harrisHodgePELUnit C)
      (D.harrisHodgePELUnit_skew C) p g))

private def fromCoarseFrame (e : X.AwayFrame hAway compatibility a)
    (he : η.orbit a = TameOrbit.mk W (fun x => e.1 x)) (w : W.subgroup) :
    TameRefinementFibre η f a := by
  letI := precomposition (D := D) (p := p) (X.AwayTate a)
  refine ⟨TameOrbit.mk U (right (fun x => e.1 x) (w.val * f.element⁻¹)), ?_⟩
  rw [he]
  change RightOrbit.mk W.subgroup
    (right (right (fun x => e.1 x) (w.val * f.element⁻¹)) f.element) = _
  rw [right_mul, inv_mul_cancel_right]
  exact (RightOrbit.mk_eq_mk W.subgroup _ _).mpr ⟨w.val⁻¹, W.subgroup.inv_mem w.property,
    by rw [right_mul, mul_inv_cancel, right_one]⟩

private theorem fromCoarseFrame_surjective (e : X.AwayFrame hAway compatibility a)
    (he : η.orbit a = TameOrbit.mk W (fun x => e.1 x)) :
    Function.Surjective (fromCoarseFrame η f a e he) := by
  let := precomposition (D := D) (p := p) (X.AwayTate a)
  rintro ⟨q, hq⟩
  obtain ⟨r, hr⟩ := Quotient.exists_rep q
  change TameOrbit.mk U r = q at hr
  rw [← hr, he] at hq
  change RightOrbit.mk W.subgroup (right r f.element) =
    RightOrbit.mk W.subgroup (fun x => e.1 x) at hq
  obtain ⟨w, hw, hw_eq⟩ := (RightOrbit.mk_eq_mk W.subgroup _ _).mp hq.symm
  refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
  change RightOrbit.mk U.subgroup (right (fun x => e.1 x) (w * f.element⁻¹)) = q
  rw [← right_mul, ← hw_eq, right_mul, mul_inv_cancel, right_one]
  exact hr

/-- Every refinement of a coarse compatible orbit is a compatible orbit. -/
theorem represented (q : TameRefinementFibre η f a) :
    ∃ e : X.AwayFrame hAway compatibility a, q.val = TameOrbit.mk U (fun x => e.1 x) := by
  obtain ⟨e, he⟩ := η.represented a
  obtain ⟨w, rfl⟩ := fromCoarseFrame_surjective η f a e he q
  exact ⟨frameRight a e (w.val * f.element⁻¹), rfl⟩

private theorem fromCoarseFrame_eq_of_coset_eq (e : X.AwayFrame hAway compatibility a)
    (he : η.orbit a = TameOrbit.mk W (fun x => e.1 x)) (v w : W.subgroup)
    (hvw : (QuotientGroup.mk (v.val * f.element⁻¹) : G ⧸ U.subgroup) =
      QuotientGroup.mk (w.val * f.element⁻¹)) :
    fromCoarseFrame η f a e he v = fromCoarseFrame η f a e he w := by
  let := precomposition (D := D) (p := p) (X.AwayTate a)
  apply Subtype.ext
  apply (RightOrbit.mk_eq_mk U.subgroup _ _).mpr
  refine ⟨(v.val * f.element⁻¹)⁻¹ * (w.val * f.element⁻¹), QuotientGroup.eq.mp hvw, ?_⟩
  rw [right_mul, mul_inv_cancel_left]

instance : Finite (TameRefinementFibre η f a) := by
  classical
  let : FiniteDimensional K A := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  obtain ⟨e, he⟩ := η.represented a
  let F := ((fun w : G => (QuotientGroup.mk (w * f.element⁻¹) : G ⧸ U.subgroup)) ''
    (W.subgroup : Set G))
  have hf : F.Finite := CompactOpenLevel.cosetImage_finite W U f.element⁻¹
  let : Finite F := hf.to_subtype
  let pick (q : F) : W.subgroup := ⟨q.property.choose, q.property.choose_spec.1⟩
  let toFibre (q : F) := fromCoarseFrame η f a e he (pick q)
  apply Finite.of_surjective toFibre
  intro z
  obtain ⟨w, rfl⟩ := fromCoarseFrame_surjective η f a e he z
  let q : F := ⟨QuotientGroup.mk (w.val * f.element⁻¹), w.val, w.property, rfl⟩
  exact ⟨q, fromCoarseFrame_eq_of_coset_eq η f a e he (pick q) w q.property.choose_spec.2⟩

attribute [local instance] Tate.rationalTopology

private theorem continuous_awayFrame (e : X.AwayFrame hAway compatibility a) :
    let : TopologicalSpace V := moduleTopology R V
    Continuous (fun x : V => e.1 x) := by
  let : TopologicalSpace V := moduleTopology R V
  let T := Over.mk a.hom
  let := scalarExtensionAlgebraModule A A R
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian T hAway X.rationalAction
  let := Tate.primeToFiniteAdeleModule X.abelian T hAway
  let : IsTopologicalAddGroup (X.AwayTate a) := Tate.rationalAway_topologicalAddGroup X.abelian T p
  let : ContinuousSMul R (X.AwayTate a) := Tate.primeToFiniteAdeleModule_continuousSMul X.abelian T hAway
  let eR : V →ₗ[R] X.AwayTate a :=
    { toFun := e.1
      map_add' := e.1.map_add
      map_smul' := fun r x => by
        rw [← scalarExtensionAlgebraModule_one_tmul_smul A A R r x, e.1.map_smul]
        change Tate.primeToFiniteAdeleAlgebraAction X.abelian T hAway X.rationalAction
          ((1 : A) ⊗ₜ[ℚ] r) (e.1 x) = _
        rw [Tate.primeToFiniteAdeleAlgebraAction_tmul, map_one, map_one]
        rfl }
  exact IsModuleTopology.continuous_of_linearMap eR

private def coarseCoordinate (e : X.AwayFrame hAway compatibility a)
    (he : η.orbit a = TameOrbit.mk W (fun x => e.1 x))
    (γ : FundamentalGroup a.hom a.finiteFibers) :
    {w : W.subgroup // (X.awayPath γ.asIso ∘ (fun x => e.1 x)) =
      (fun x => e.1 (x * pointValue w.val))} := by
  letI := precomposition (D := D) (p := p) (X.AwayTate a)
  have hγ := η.transport γ.asIso
  rw [he, TameOrbit.postcomp_mk] at hγ
  let hex := (RightOrbit.mk_eq_mk W.subgroup _ _).mp hγ.symm
  exact ⟨⟨hex.choose, hex.choose_spec.1⟩, hex.choose_spec.2⟩

/-- The action on the finite refinement fibre is continuous for its discrete topology. -/
theorem continuousSMul_discrete :
    let : TopologicalSpace (TameRefinementFibre η f a) := ⊥
    ContinuousSMul (FundamentalGroup a.hom a.finiteFibers) (TameRefinementFibre η f a) := by
  classical
  let : TopologicalSpace (TameRefinementFibre η f a) := ⊥
  let : DiscreteTopology (TameRefinementFibre η f a) := ⟨rfl⟩
  let : TopologicalSpace V := moduleTopology R V
  let : FiniteDimensional K A := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  let : IsTopologicalRing V := IsModuleTopology.isTopologicalRing R _
  let : T2Space (X.AwayTate a) := Tate.rationalAway_t2Space X.abelian (Over.mk a.hom) p
  let : CompactSpace W.subgroup := isCompact_iff_compactSpace.mp W.isCompact
  let := precomposition (D := D) (p := p) (X.AwayTate a)
  obtain ⟨e, he⟩ := η.represented a
  let Γa := FundamentalGroup a.hom a.finiteFibers
  let coord (γ : Γa) := (coarseCoordinate η a e he γ).val
  let ev (w : W.subgroup) : X.AwayTate a := e.1 (pointValue w.val)
  have hev : Topology.IsEmbedding ev :=
    (((continuous_awayFrame a e).comp continuous_pointValue).comp
      continuous_subtype_val).isClosedEmbedding
        (e.1.injective.comp (pointValue_injective.comp Subtype.val_injective)) |>.isEmbedding
  have hcoord : Continuous coord := hev.continuous_iff.mpr (by
    have hmono := (Tate.continuous_rationalAwayMonodromy X.abelian a.hom a.finiteFibers
      torsionFiniteEtale p (awayIndex_isUnit s)).comp
        (continuous_id.prodMk (continuous_const (y := e.1 1)))
    refine hmono.congr (fun γ => ?_)
    have hγ := congrFun (coarseCoordinate η a e he γ).property 1
    change (X.awayPath γ.asIso) (e.1 1) = e.1 (1 * pointValue (coord γ).val) at hγ
    change (X.awayPath γ.asIso) (e.1 1) = e.1 (pointValue (coord γ).val)
    simpa only [one_mul] using hγ)
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro z
  obtain ⟨w, rfl⟩ := fromCoarseFrame_surjective η f a e he z
  let k := w.val * f.element⁻¹
  have hopen : IsOpen {γ : Γa | k⁻¹ * ((coord γ).val * k) ∈ U.subgroup} :=
    U.openSubgroup.isOpen.preimage
      ((continuous_const (y := k⁻¹)).mul ((continuous_subtype_val.comp hcoord).mul_const k))
  convert hopen using 1
  ext γ
  change γ • fromCoarseFrame η f a e he w = fromCoarseFrame η f a e he w ↔ _
  rw [Subtype.ext_iff]
  change RightOrbit.mk U.subgroup (X.awayPath γ.asIso ∘ right (fun x => e.1 x) k) =
    RightOrbit.mk U.subgroup (right (fun x => e.1 x) k) ↔ _
  have hc : X.awayPath γ.asIso ∘ right (fun x => e.1 x) k =
      right (right (fun x => e.1 x) (coord γ).val) k := by
    funext x
    exact congrFun (coarseCoordinate η a e he γ).property (x * pointValue k)
  rw [hc, right_mul, eq_comm, RightOrbit.mk_eq_mk]
  constructor
  · rintro ⟨u, hu, heq⟩
    rw [right_mul] at heq
    have hk := frame_right_injective a e heq
    change k⁻¹ * ((coord γ).val * k) ∈ U.subgroup
    rwa [hk, inv_mul_cancel_left]
  · intro hm
    exact ⟨_, hm, by rw [right_mul, mul_inv_cancel_left]⟩

end TameRefinementFibre
end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
