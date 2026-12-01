import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionEulerPoincareInputs
import Langlands.Correspondence.Laumon.TorsionEulerPoincareFormulaSteps
import Langlands.Correspondence.Laumon.TorsionCompactEulerAdditivity
import Langlands.Correspondence.Laumon.TorsionCompletionSwanAdditivity
import Langlands.Representation.Finite.ModularArtinInduction
import WeilConjectures.ConstructibleSheaf.LisseModuleTrivializingTorsor
import WeilConjectures.AlgebraicGeometry.Morphisms.FiniteRingTorsorModuleDescent
import WeilConjectures.AlgebraicGeometry.Morphisms.FiniteRingTorsorModuleComparisons
import WeilConjectures.ConstructibleSheaf.EtaleDescent
import WeilConjectures.ConstructibleSheaf.OpenClosed
import WeilConjectures.Mathlib.Topology.KrullDimension
import WeilConjectures.AlgebraicGeometry.Lisse.Finite.LisseFiniteEtaleFiltration
import WeilConjectures.AlgebraicGeometry.EtaleLowerShriekConstantConstructible

/-!
# Reduction of the finite-coefficient Euler characteristic formula to three inputs

`TorsionEulerPoincareFormulaStatement` (in `TorsionEulerPoincareInputs`) is the
Grothendieck–Ogg–Shafarevich formula
`χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, Λ) - Σ_{z ∉ U} deg(z) · sw_z(F)` for a finite locally constant
sheaf `F` of vector spaces over a finite field `Λ` on a nonempty open `U` of a proper smooth
integral curve `X` over a finite field `k` of characteristic different from that of `Λ`. This
module follows Raynaud's proof (Raynaud 1965, §4, pp. 133–137). It uses five of its steps
(a)–(e). It states and proves (a) (`torsionCompletionSwanAdditivity`, from
`torsionCompletionSwan_add_of_ringChar_ne` of `TorsionCompletionSwanAdditivity`), takes (d) from
`Langlands.FiniteRep.modularArtinInduction` (module `ModularArtinInduction`), and takes (b), (c)
and (e) as hypotheses; they are the propositions stated in `TorsionEulerPoincareFormulaSteps`,
which neither module proves:

* (a) `TorsionCompletionSwanAdditivityStatement`: the torsion Swan conductor is additive on short
  exact sequences (Raynaud, §1, Proposition 1 (a), p. 131);
* (b) `TorsionFinitePushforwardStatement`: the formula holds for a sheaf on a finite cover if and
  only if it holds for its direct image (Raynaud, §4, Lemme 1, pp. 133–134);
* (c) `GaloisCoverInductionStatement`: the sheaf attached to a representation induced from a
  subgroup `H` of the group of a Galois cover is the direct image of the sheaf attached to the
  representation of `H` on the quotient cover (Raynaud, §4, p. 137);
* (d) `Langlands.FiniteRep.ModularArtinInductionStatement`: an additive function on
  representations over a finite field that vanishes on representations induced from cyclic
  subgroups of order prime to the characteristic vanishes. This is a derived refinement of
  Artin's induction theorem for modular representations (Serre, *Linear Representations of
  Finite Groups*, §17.2, Theorem 40, p. 140), which induces from all cyclic subgroups, as does
  Raynaud's induction step (§4, p. 136); Raynaud passes to a cyclic group acting simply and
  faithfully, hence of order prime to the characteristic, only afterwards (§4, p. 137);
* (e) `TorsionPrimeToCharGaloisCoverStatement`: the formula holds for sheaves trivialized by a
  Galois cover of order prime to the characteristic of `Λ` (Raynaud, §4, Lemme 2, pp. 134–136,
  and the last step of the proof, p. 137).

`torsionEulerPoincareFormulaStatement_of_reductionInputs` derives
`TorsionEulerPoincareFormulaStatement` from (b), (c) and (e), and
`torsionEulerPoincareFormulaStatement_of_reductionInputStatement` from their conjunction
`TorsionEulerPoincareFormulaReductionInputStatement`. The formula holds for `F` exactly when the
defect `torsionEulerPoincareDefect` vanishes. A connected Galois cover with group `Q`
trivializes `F`, and `F` is the sheaf attached to a finite-dimensional representation `M` of
`Q`. The defect of the sheaf attached to a representation is additive on short exact sequences,
by (a), `torsionCompactEulerCharacteristic_add` and the exactness of the attached-sheaf functor
(`galoisCover_associatedModule_exact`), and it vanishes on representations induced from cyclic
subgroups of order prime to the characteristic of `Λ`, by (c), (b) and (e). By (d) it vanishes
on `M`.
-/

noncomputable section

universe u v

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Etale

set_option synthInstance.maxHeartbeats 400000 in
/-- **(a) Additivity of the torsion Swan conductor** (Raynaud 1965, §1, Proposition 1 (a),
p. 131). Let `X` be a proper smooth integral curve over a finite field `k`, `U ⊆ X` a nonempty
open, `Λ` a finite field whose characteristic differs from that of `k`, and
`0 → F₁ → F₂ → F₃ → 0` a short exact sequence of finite locally constant étale sheaves of
`Λ`-modules on `U`. For every closed point `z` of `X` and every completion choice `c` at `z`,
`torsionCompletionSwan Λ F₂ c.datum = torsionCompletionSwan Λ F₁ c.datum +
torsionCompletionSwan Λ F₃ c.datum`.

Mathematically: the local Galois modules `M_i` of the `F_i` form a short exact sequence of
finite `Λ`-modules. For `v > 0` the upper ramification group `G^v` lies in the wild inertia
group, a pro-`p`-group with `p` the characteristic of `k`, so it acts on each `M_i` through a
finite `p`-group, whose order is invertible in `Λ`; hence `M ↦ M^{G^v}` is exact on the sequence
and the integrands `log_{|Λ|} (|M_i| / |M_i^{G^v}|) = dim M_i - dim M_i^{G^v}` add up. They are
bounded, decreasing in `v` and zero for large `v`, so the integrals add up. -/
def TorsionCompletionSwanAdditivityStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
    (U : X.left.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ] [Finite Λ],
    ringChar Λ ≠ ringChar k →
    ∀ (S : ShortComplex (Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))),
      S.ShortExact → Scheme.IsFiniteLocallyConstantSheaf S.X₁ →
      Scheme.IsFiniteLocallyConstantSheaf S.X₂ → Scheme.IsFiniteLocallyConstantSheaf S.X₃ →
      ∀ (z : X.left.finitePoints) (c : PointCompletionChoice X.left z),
        torsionCompletionSwan Λ S.X₂ c.datum =
          torsionCompletionSwan Λ S.X₁ c.datum + torsionCompletionSwan Λ S.X₃ c.datum

/-- **(a) holds**: `TorsionCompletionSwanAdditivityStatement` is
`torsionCompletionSwan_add_of_ringChar_ne` (in `TorsionCompletionSwanAdditivity`), whose
hypothesis that `F₂` is a finite sheaf is part of finite local constancy. -/
theorem torsionCompletionSwanAdditivity : TorsionCompletionSwanAdditivityStatement.{u} := by
  intro k _ _ X _ _ _ U _ Λ _ _ hΛ S hS _ _ _ _ c
  exact torsionCompletionSwan_add_of_ringChar_ne k X hΛ hS c.datum

section Glue

/-- In a short exact sequence `0 → V₁ → V₂ → V₃ → 0` of vector spaces with `V₂`
finite-dimensional, `dim V₂ = dim V₁ + dim V₃`. -/
theorem finrank_eq_add_of_shortExact {Λ : Type v} [Field Λ] {S : ShortComplex (ModuleCat.{v} Λ)}
    (hS : S.ShortExact) [FiniteDimensional Λ S.X₂] :
    Module.finrank Λ S.X₂ = Module.finrank Λ S.X₁ + Module.finrank Λ S.X₃ := by
  have hf : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).1 hS.mono_f
  have hg : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).1 hS.epi_g
  have hn := LinearMap.finrank_range_add_finrank_ker S.g.hom
  rw [← hS.exact.moduleCat_range_eq_ker, LinearMap.range_eq_top.2 hg, finrank_top,
    LinearMap.finrank_range_of_inj hf] at hn
  omega

/-- `χ_c(Y_k̄, G)` depends only on the isomorphism class of `G`. -/
theorem torsionCompactEulerCharacteristic_congr (Λ : Type (u + 1)) [Field Λ] {k : Type u}
    [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [HasCompactification f]
    {G G' : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (e : G ≅ G') :
    torsionCompactEulerCharacteristic Λ f G = torsionCompactEulerCharacteristic Λ f G' := by
  unfold torsionCompactEulerCharacteristic
  refine finsum_congr fun i ↦ ?_
  congr 2
  refine LinearEquiv.finrank_eq (Iso.toLinearEquiv ?_)
  exact (Etale.compactlySupportedCohomology _ _ i).mapIso
    (Functor.mapIso _ ((Etale.upperStar (ModuleCat.{u + 1} Λ) f.geometricFiberProj).mapIso e))

section LocalTerms

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable {Λ : Type (u + 1)} [Field Λ] {C : Scheme.{u}} [IsIntegral C] {U : C.Opens} [Nonempty U]

/-- The generic rank depends only on the isomorphism class of the sheaf. -/
theorem torsionGenericRank_congr {F F' : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)}
    (e : F ≅ F') : torsionGenericRank Λ U F = torsionGenericRank Λ U F' :=
  LinearEquiv.finrank_eq (((Scheme.pointSmallEtale (curveGeometricGenericPoint U)).sheafFiber
    (A := ModuleCat.{u + 1} Λ)).mapIso e).toLinearEquiv

/-- The torsion Swan conductor computed with a completion datum depends only on the
isomorphism class of the sheaf. -/
theorem torsionCompletionSwan_congr {W : C.Opens} [Nonempty W]
    {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}
    {F F' : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)} (e : F ≅ F')
    (D : PlaceCompletionDatum C W Q) :
    torsionCompletionSwan Λ F D = torsionCompletionSwan Λ F' D := by
  let E : torsionBoundaryModule Λ F Q ≅ torsionBoundaryModule Λ F' Q :=
    ((Scheme.galoisPoint (placeDecompositionField C W Q)
      (SeparableClosure C.functionField)).sheafFiberAction (Scheme.galoisPointAct _ _)).mapIso
      ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).mapIso
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).mapIso e))
  let φ := ((Action.forget _ _).mapIso E).addCommGroupIsoToAddEquiv
  have hcomm : ∀ g m, φ (((torsionBoundaryModule Λ F Q).ρ g).asHom.hom m) =
      ((torsionBoundaryModule Λ F' Q).ρ g).asHom.hom (φ m) := fun g m ↦
    congr($(E.hom.comm g).hom m)
  have h1 : Nat.card (torsionBoundaryModule Λ F Q).V = Nat.card (torsionBoundaryModule Λ F' Q).V :=
    Nat.card_congr φ.toEquiv
  have h2 : ∀ v : ℝ, Nat.card {m : (torsionBoundaryModule Λ F Q).V //
        ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
          (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ)) v,
          ((torsionBoundaryModule Λ F Q).ρ (D.φ g)).asHom.hom m = m} =
      Nat.card {m : (torsionBoundaryModule Λ F' Q).V //
        ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
          (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ)) v,
          ((torsionBoundaryModule Λ F' Q).ρ (D.φ g)).asHom.hom m = m} := fun v ↦
    Nat.card_congr (φ.toEquiv.subtypeEquiv fun m ↦ forall₂_congr fun g _ ↦ by
      change _ ↔ ((torsionBoundaryModule Λ F' Q).ρ (D.φ g)).asHom.hom (φ m) = φ m
      rw [← hcomm]
      exact φ.injective.eq_iff.symm)
  simp only [torsionCompletionSwan, h1, h2]

/-- `torsionPointSwan` depends only on the isomorphism class of the sheaf. -/
theorem torsionPointSwan_congr {F F' : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)}
    (e : F ≅ F') (z : C) : torsionPointSwan Λ U F z = torsionPointSwan Λ U F' z := by
  unfold torsionPointSwan
  split
  · exact torsionCompletionSwan_congr e _
  · rfl

end LocalTerms

set_option synthInstance.maxHeartbeats 400000 in
/-- The Euler characteristic formula holds for a sheaf if and only if it holds for an isomorphic
one. -/
theorem torsionEulerPoincareFormulaHolds_congr (k : Type u) [Field k] [Fintype k]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [IsIntegral X.left] (U : X.left.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ]
    {F F' : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)} (e : F ≅ F') :
    TorsionEulerPoincareFormulaHolds k X U Λ F ↔ TorsionEulerPoincareFormulaHolds k X U Λ F' := by
  unfold TorsionEulerPoincareFormulaHolds
  rw [torsionCompactEulerCharacteristic_congr Λ _ e, torsionGenericRank_congr e]
  simp only [torsionPointSwan_congr e]

/-- A finite sum over the points satisfying a predicate with finitely many solutions is
additive. -/
theorem finsum_mem_setOf_add {α : Type*} {p : α → Prop} (hp : {a | p a}.Finite) (f g : α → ℝ) :
    ∑ᶠ (a) (_ : p a), (f a + g a) = ∑ᶠ (a) (_ : p a), f a + ∑ᶠ (a) (_ : p a), g a :=
  finsum_mem_add_distrib hp

/-- A constant étale sheaf with finite value is finite locally constant. -/
theorem isFiniteLocallyConstantSheaf_constantSheaf (T : Scheme.{u}) {Λ : Type (u + 1)}
    [CommRing Λ] (M : ModuleCat.{u + 1} Λ) [Finite M] :
    Scheme.IsFiniteLocallyConstantSheaf
      ((constantSheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj M) := by
  have hc : ((constantSheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj M).IsConstant
      T.smallEtaleTopology := Sheaf.isConstant_of_iso _ (Iso.refl _)
  have hl := hc.isLocallyConstantSheaf
  refine { toIsLocallyConstantSheaf := hl, isFinitelyGenerated_sheafFiber := ?_ }
  intro Ω _ _ t
  have : Limits.PreservesFilteredColimitsOfSize.{u, u}
      (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
    Limits.preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  have hM : ConcreteCategory.IsFinitelyGenerated M :=
    (ModuleCat.isFinitelyGenerated_iff M).2 Module.Finite.of_finite
  exact hM.of_iso ((Scheme.pointSmallEtale t).sheafFiberConstantSheafIso M).symm

section GaloisCover

variable (Λ : Type (u + 1)) [CommRing Λ] {V : Scheme.{u}} {P : Type u} [Group P] [Finite P]
  (c : Scheme.GaloisCover (ULift.{u + 1} P) V)

/-- At a separably closed geometric point, the stalk of the sheaf associated with a
representation `N` of the Galois group of a finite Galois cover is the underlying module of
`N`, naturally in `N`. -/
theorem galoisCover_associatedModule_sheafFiber (Ω : Type u) [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ V) :
    Nonempty (c.associatedModuleFunctorOver Λ ⋙
        (Scheme.pointSmallEtale s).sheafFiber (A := ModuleCat.{u + 1} Λ) ≅
      forget₂ (Rep.{u + 1} Λ P) (ModuleCat.{u + 1} Λ)) := by
  classical
  let C := ModuleCat.{u + 1} Λ
  let T := c.associatedModuleFunctorOver Λ
  obtain ⟨⟨eπ⟩, -⟩ := c.associatedModuleFunctorOver_comparisons Λ
  let := c.etale
  have : PreservesFilteredColimitsOfSize.{u, u} (forget C) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  obtain ⟨y, hy⟩ := c.surjective.surj (s default)
  obtain ⟨t, ht, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed c.π s y (by simpa using hy)
  let S := (Scheme.pointSmallEtale t).sheafFiber (A := C)
  let U := forget₂ (Rep.{u + 1} Λ P) C
  let ebase : Etale.upperStar C c.π ⋙ S ≅ (Scheme.pointSmallEtale s).sheafFiber (A := C) :=
    Etale.upperStarCompSheafFiberIso C c.π t ≪≫ eqToIso (by rw [ht])
  exact ⟨Functor.isoWhiskerLeft T ebase.symm ≪≫
    (Functor.associator T (Etale.upperStar C c.π) S).symm ≪≫
    Functor.isoWhiskerRight eπ S ≪≫
    Functor.associator U (constantSheaf c.P.smallEtaleTopology C) S ≪≫
    Functor.isoWhiskerLeft U
      ((Scheme.pointSmallEtale t).constantSheafCompSheafFiberIso c.P.smallEtaleTopology C) ≪≫
    Functor.rightUnitor U⟩

/-- The sheaf associated with representations of the Galois group of a finite Galois cover is
an exact functor: its stalks at geometric points are the underlying modules, and stalks at
geometric points detect limits and colimits. -/
theorem galoisCover_associatedModule_exact :
    PreservesFiniteLimits (c.associatedModuleFunctorOver Λ) ∧
      PreservesFiniteColimits (c.associatedModuleFunctorOver Λ) := by
  let C := ModuleCat.{u + 1} Λ
  let T := c.associatedModuleFunctorOver Λ
  let I := (ObjectProperty.ofObj V.uliftPointSmallEtale).FullSubcategory
  let S (Φ : I) := Φ.obj.sheafFiber (A := C)
  have hcomp (Φ : I) : PreservesFiniteLimits (T ⋙ S Φ) ∧
      PreservesFiniteColimits (T ⋙ S Φ) := by
    obtain ⟨Φ, ⟨x⟩⟩ := Φ
    obtain ⟨τ⟩ := galoisCover_associatedModule_sheafFiber Λ c
      (AlgebraicClosure (V.residueField x)) (V.algClosurePoint x)
    let e : T ⋙ (V.uliftPointSmallEtale x).sheafFiber (A := C) ≅
        forget₂ (Rep.{u + 1} Λ P) C :=
      Functor.isoWhiskerLeft T
        ((Scheme.pointSmallEtale (V.algClosurePoint x)).uliftSheafFiberIso C) ≪≫ τ
    exact ⟨preservesFiniteLimits_of_natIso e.symm,
      preservesFiniteColimits_of_natIso e.symm⟩
  have hcons := Scheme.jointlyReflectIsomorphisms_ulift_pointSmallEtale V C
  constructor
  · constructor
    intro J _ _
    constructor
    intro K
    apply preservesLimit_of_preserves_limit_cone (limit.isLimit K)
    apply hcons.jointlyReflectsLimit
    intro Φ
    have : PreservesFiniteLimits (T ⋙ S Φ) := (hcomp Φ).1
    exact isLimitOfPreserves (T ⋙ S Φ) (limit.isLimit K)
  · constructor
    intro J _ _
    constructor
    intro K
    apply preservesColimit_of_preserves_colimit_cocone (colimit.isColimit K)
    apply hcons.jointlyReflectsColimit
    intro Φ
    have : PreservesFiniteColimits (T ⋙ S Φ) := (hcomp Φ).2
    exact isColimitOfPreserves (T ⋙ S Φ) (colimit.isColimit K)

/-- The sheaf associated with a finite representation of the Galois group of a finite Galois
cover is finite locally constant: its pullback to the cover is constant with finite value. -/
theorem isFiniteLocallyConstantSheaf_associatedModule (N : Rep.{u + 1} Λ P) [Finite N.V] :
    Scheme.IsFiniteLocallyConstantSheaf ((c.associatedModuleFunctorOver Λ).obj N) := by
  obtain ⟨⟨eπ⟩, -⟩ := c.associatedModuleFunctorOver_comparisons Λ
  have := c.etale
  have := c.surjective
  have : Finite ((forget₂ (Rep.{u + 1} Λ P) (ModuleCat.{u + 1} Λ)).obj N) := ‹Finite N.V›
  have hN := isFiniteLocallyConstantSheaf_constantSheaf c.P
    ((forget₂ (Rep.{u + 1} Λ P) (ModuleCat.{u + 1} Λ)).obj N)
  have : Scheme.IsFiniteLocallyConstantSheaf ((Etale.upperStar (ModuleCat.{u + 1} Λ) c.π).obj
      ((c.associatedModuleFunctorOver Λ).obj N)) :=
    Scheme.IsFiniteLocallyConstantSheaf.of_iso
      (F := (constantSheaf c.P.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj
        ((forget₂ (Rep.{u + 1} Λ P) (ModuleCat.{u + 1} Λ)).obj N)) (eπ.app N).symm
  exact Scheme.IsFiniteLocallyConstantSheaf.of_upperStar_of_etale c.π _

end GaloisCover

/-- The generic rank of the sheaf associated with a representation `N` of the Galois group of a
finite Galois cover of `U` is the dimension of `N`. -/
theorem torsionGenericRank_associatedModule {Λ : Type (u + 1)} [Field Λ] {C : Scheme.{u}}
    [IsIntegral C] {U : C.Opens} [Nonempty U] {P : Type u} [Group P] [Finite P]
    (c : Scheme.GaloisCover (ULift.{u + 1} P) U) (N : Rep.{u + 1} Λ P) :
    torsionGenericRank Λ U ((c.associatedModuleFunctorOver Λ).obj N) = Module.finrank Λ N.V := by
  obtain ⟨e⟩ := galoisCover_associatedModule_sheafFiber Λ c _ (curveGeometricGenericPoint U)
  exact LinearEquiv.finrank_eq (e.app N).toLinearEquiv

set_option synthInstance.maxHeartbeats 400000 in
/-- The defect `χ_c(U_k̄, F) - rk(F) χ_c(U_k̄, Λ) + Σ_{x ∉ U} deg(x) sw_x(F)` of the Euler
characteristic formula; the formula holds for `F` exactly when the defect vanishes. -/
def torsionEulerPoincareDefect (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
    (U : X.left.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ]
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) : ℝ :=
  (torsionCompactEulerCharacteristic Λ (openOver X U).hom F : ℝ) -
      (torsionGenericRank Λ U F : ℝ) *
        torsionCompactEulerCharacteristic Λ (openOver X U).hom (constantTorsionSheaf Λ U) +
    ∑ᶠ (z : X.left.finitePoints) (_ : z.1 ∉ U),
      (X.hom.degreeOver z.1 : ℝ) * torsionPointSwan Λ U F z

section Defect

variable (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
  (U : X.left.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ]

set_option synthInstance.maxHeartbeats 400000 in
/-- The Euler characteristic formula holds for `F` if and only if its defect vanishes. -/
theorem torsionEulerPoincareFormulaHolds_iff_defect_eq_zero
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) :
    TorsionEulerPoincareFormulaHolds k X U Λ F ↔ torsionEulerPoincareDefect k X U Λ F = 0 := by
  unfold TorsionEulerPoincareFormulaHolds torsionEulerPoincareDefect
  constructor <;> intro h <;> linarith

omit [Fintype k] in
/-- On a proper smooth curve, only finitely many closed points lie outside a nonempty open
subset. -/
theorem finite_setOf_finitePoints_not_mem :
    {z : X.left.finitePoints | z.1 ∉ U}.Finite := by
  have hdim : topologicalKrullDim X.left ≤ 1 := by
    exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension X.hom 1
  have hne : (U : Set X.left).Nonempty := ⟨_, (Classical.arbitrary U).2⟩
  exact (U.isOpen.finite_compl_of_topologicalKrullDim_le_one hdim hne).preimage
    Subtype.val_injective.injOn

set_option synthInstance.maxHeartbeats 400000 in
/-- The defect of the Euler characteristic formula is additive on short exact sequences of
finite locally constant sheaves whose generic ranks add up. -/
theorem torsionEulerPoincareDefect_add [Finite Λ] (hΛ : ringChar Λ ≠ ringChar k)
    (S : ShortComplex (Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)))
    (hS : S.ShortExact) [i₁ : Scheme.IsFiniteLocallyConstantSheaf S.X₁]
    [i₂ : Scheme.IsFiniteLocallyConstantSheaf S.X₂] [i₃ : Scheme.IsFiniteLocallyConstantSheaf S.X₃]
    (hrk : torsionGenericRank Λ U S.X₂ = torsionGenericRank Λ U S.X₁ + torsionGenericRank Λ U S.X₃) :
    torsionEulerPoincareDefect k X U Λ S.X₂ =
      torsionEulerPoincareDefect k X U Λ S.X₁ + torsionEulerPoincareDefect k X U Λ S.X₃ := by
  have : Scheme.IsConstructibleSheaf S.X₁ := Scheme.IsFiniteLocallyConstantSheaf.isConstructibleSheaf i₁
  have : Scheme.IsConstructibleSheaf S.X₂ := Scheme.IsFiniteLocallyConstantSheaf.isConstructibleSheaf i₂
  have : Scheme.IsConstructibleSheaf S.X₃ := Scheme.IsFiniteLocallyConstantSheaf.isConstructibleSheaf i₃
  have hχ := torsionCompactEulerCharacteristic_add Λ (openOver X U).hom hΛ hS
  have hswz : ∀ z : X.left.finitePoints, torsionPointSwan Λ U S.X₂ z =
      torsionPointSwan Λ U S.X₁ z + torsionPointSwan Λ U S.X₃ z := by
    intro z
    unfold torsionPointSwan
    split
    · exact torsionCompletionSwanAdditivity k X U Λ hΛ S hS i₁ i₂ i₃ z _
    · simp
  have hsw : ∑ᶠ (z : X.left.finitePoints) (_ : z.1 ∉ U),
        (X.hom.degreeOver z.1 : ℝ) * torsionPointSwan Λ U S.X₂ z =
      (∑ᶠ (z : X.left.finitePoints) (_ : z.1 ∉ U),
        (X.hom.degreeOver z.1 : ℝ) * torsionPointSwan Λ U S.X₁ z) +
      ∑ᶠ (z : X.left.finitePoints) (_ : z.1 ∉ U),
        (X.hom.degreeOver z.1 : ℝ) * torsionPointSwan Λ U S.X₃ z := by
    rw [← finsum_mem_setOf_add (finite_setOf_finitePoints_not_mem k X U)]
    refine finsum_congr fun z ↦ finsum_congr fun _ ↦ ?_
    rw [← mul_add, hswz z]
  unfold torsionEulerPoincareDefect
  rw [hχ, hrk, hsw]
  push_cast
  ring

end Defect

set_option synthInstance.maxHeartbeats 400000 in
/-- For a finite Galois cover `c` of `U` with group `Q`, the defect of the Euler characteristic
formula, evaluated on the sheaves associated with representations of `Q`, is additive on short
exact sequences of finite-dimensional representations. -/
theorem torsionEulerPoincareDefect_associatedModule_add (k : Type u) [Field k] [Fintype k]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [IsIntegral X.left] (U : X.left.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ] [Finite Λ]
    (hΛ : ringChar Λ ≠ ringChar k) {Q : Type u} [Group Q] [Finite Q]
    (c : Scheme.GaloisCover (ULift.{u + 1} Q) U) (S : ShortComplex (Rep.{u + 1} Λ Q))
    (hS : S.ShortExact) (h₂ : FiniteDimensional Λ S.X₂.V) :
    torsionEulerPoincareDefect k X U Λ ((c.associatedModuleFunctorOver Λ).obj S.X₂) =
      torsionEulerPoincareDefect k X U Λ ((c.associatedModuleFunctorOver Λ).obj S.X₁) +
        torsionEulerPoincareDefect k X U Λ ((c.associatedModuleFunctorOver Λ).obj S.X₃) := by
  have : Finite S.X₂.V := Module.finite_of_finite Λ
  have : Finite S.X₁.V :=
    Finite.of_injective _ ((Rep.mono_iff_injective S.f).1 hS.mono_f)
  have : Finite S.X₃.V :=
    Finite.of_surjective _ ((Rep.epi_iff_surjective S.g).1 hS.epi_g)
  obtain ⟨hl, hr⟩ := galoisCover_associatedModule_exact Λ c
  have hS' := hS.map_of_exact (c.associatedModuleFunctorOver Λ)
  have i₁ : Scheme.IsFiniteLocallyConstantSheaf (S.map (c.associatedModuleFunctorOver Λ)).X₁ :=
    isFiniteLocallyConstantSheaf_associatedModule Λ c S.X₁
  have i₂ : Scheme.IsFiniteLocallyConstantSheaf (S.map (c.associatedModuleFunctorOver Λ)).X₂ :=
    isFiniteLocallyConstantSheaf_associatedModule Λ c S.X₂
  have i₃ : Scheme.IsFiniteLocallyConstantSheaf (S.map (c.associatedModuleFunctorOver Λ)).X₃ :=
    isFiniteLocallyConstantSheaf_associatedModule Λ c S.X₃
  have : FiniteDimensional Λ (S.map (forget₂ (Rep.{u + 1} Λ Q) (ModuleCat.{u + 1} Λ))).X₂ := h₂
  have hrk : Module.finrank Λ S.X₂.V = Module.finrank Λ S.X₁.V + Module.finrank Λ S.X₃.V :=
    finrank_eq_add_of_shortExact
      (hS.map_of_exact (forget₂ (Rep.{u + 1} Λ Q) (ModuleCat.{u + 1} Λ)))
  have h := torsionEulerPoincareDefect_add k X U Λ hΛ (S.map (c.associatedModuleFunctorOver Λ))
    hS' (by
      simpa only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃,
        torsionGenericRank_associatedModule] using hrk)
  simpa only [ShortComplex.map_X₁, ShortComplex.map_X₂, ShortComplex.map_X₃] using h

set_option synthInstance.maxHeartbeats 400000 in
/-- **The finite-coefficient Euler characteristic formula from its reduction inputs**
(Raynaud 1965, §4, end of the proof of Théorème 1, pp. 136–137): the inputs (b), (c), (e) imply
`TorsionEulerPoincareFormulaStatement`; (a) is `torsionCompletionSwanAdditivity` and (d) is
`Langlands.FiniteRep.modularArtinInduction`.

A connected Galois cover `c` of `U` with finite group `Q` trivializes `F`
(`Scheme.IsFiniteLocallyConstantSheaf.exists_galoisCover_trivializing`), and `F` is isomorphic
to the sheaf attached by `c` to a representation `M` of `Q`
(`Scheme.GaloisCover.exists_finiteRing_module_descent`), finite-dimensional since the stalks of
`F` are finite. The function `N ↦ torsionEulerPoincareDefect` of the sheaf attached to `N` is
additive on short exact sequences by (a)
(`torsionEulerPoincareDefect_associatedModule_add`). It vanishes on `Ind_H^Q N` for `H` cyclic
of order prime to the characteristic of `Λ`: by (c) the attached sheaf is a direct image
`(f|_U)_* G`, the formula holds for `G` by (e), hence for `(f|_U)_* G` by (b). By (d)
(`Langlands.FiniteRep.modularArtinInduction`) the function vanishes on `M`, so the formula holds
for `F`. -/
theorem torsionEulerPoincareFormulaStatement_of_reductionInputs
    (hb : TorsionFinitePushforwardStatement.{u})
    (hc : GaloisCoverInductionStatement.{u})
    (he : TorsionPrimeToCharGaloisCoverStatement.{u}) :
    TorsionEulerPoincareFormulaStatement.{u} := by
  intro k _ _ X _ _ _ U _ Λ _ _ hΛ F _
  change TorsionEulerPoincareFormulaHolds k X U Λ F
  obtain ⟨Q, _, _, c, _, hF⟩ :=
    Scheme.IsFiniteLocallyConstantSheaf.exists_galoisCover_trivializing (ι := Unit) fun _ ↦ F
  obtain ⟨A, _, eA⟩ := hF ()
  obtain ⟨M, ⟨eM⟩⟩ := c.exists_finiteRing_module_descent Λ Q F A eA
  let φ : Rep.{u + 1} Λ Q → ℝ := fun N ↦
    torsionEulerPoincareDefect k X U Λ ((c.associatedModuleFunctorOver Λ).obj N)
  have hind : ∀ H : Subgroup Q, IsCyclic H → ¬ ringChar Λ ∣ Nat.card H →
      ∀ N : Rep.{u + 1} Λ H, FiniteDimensional Λ N.V →
        φ ((Rep.indFunctor Λ H.subtype).obj N) = 0 := by
    intro H _ hH N hN
    obtain ⟨Y, _, _, _, f, _, _, _, c', _, hiso⟩ := hc k X U Q c H
    obtain ⟨ι⟩ := hiso Λ N
    have : Finite N.V := Module.finite_of_finite Λ
    have : Scheme.IsFiniteLocallyConstantSheaf ((c'.associatedModuleFunctorOver Λ).obj N) :=
      isFiniteLocallyConstantSheaf_associatedModule Λ c' N
    obtain ⟨⟨eπ'⟩, -⟩ := c'.associatedModuleFunctorOver_comparisons Λ
    have hY : TorsionEulerPoincareFormulaHolds k Y (f.left ⁻¹ᵁ U) Λ
        ((c'.associatedModuleFunctorOver Λ).obj N) :=
      he k Y (f.left ⁻¹ᵁ U) Λ hΛ H c' hH _ ⟨_, ⟨eπ'.app N⟩⟩
    rw [← torsionEulerPoincareFormulaHolds_iff_defect_eq_zero,
      torsionEulerPoincareFormulaHolds_congr k X U Λ ι]
    exact (hb k X Y f U Λ hΛ _).mp hY
  have hMfin : FiniteDimensional Λ M.V := by
    have : Scheme.IsFiniteLocallyConstantSheaf ((c.associatedModuleFunctorOver Λ).obj M) :=
      Scheme.IsFiniteLocallyConstantSheaf.of_iso eM.symm
    have : Scheme.IsFiniteSheaf ((Etale.upperStar (ModuleCat.{u + 1} Λ) c.π).obj
        ((c.associatedModuleFunctorOver Λ).obj M)) :=
      Scheme.IsFiniteSheaf.upperStar c.π _
    obtain ⟨⟨eπ⟩, -⟩ := c.associatedModuleFunctorOver_comparisons Λ
    have : Finite ((forget₂ (Rep.{u + 1} Λ Q) (ModuleCat.{u + 1} Λ)).obj M) :=
      Scheme.finite_of_iso_constantSheaf
        (F := (Etale.upperStar (ModuleCat.{u + 1} Λ) c.π).obj
          ((c.associatedModuleFunctorOver Λ).obj M)) (eπ.app M)
    exact Module.Finite.of_finite
  rw [torsionEulerPoincareFormulaHolds_congr k X U Λ eM.symm,
    torsionEulerPoincareFormulaHolds_iff_defect_eq_zero]
  exact Langlands.FiniteRep.modularArtinInduction.{u, u + 1} Λ Q φ (fun S hS h₂ ↦ torsionEulerPoincareDefect_associatedModule_add k X U Λ hΛ c S
    hS h₂) hind M hMfin

/-- `TorsionEulerPoincareFormulaStatement` from
`TorsionEulerPoincareFormulaReductionInputStatement`. -/
theorem torsionEulerPoincareFormulaStatement_of_reductionInputStatement
    (h : TorsionEulerPoincareFormulaReductionInputStatement.{u}) :
    TorsionEulerPoincareFormulaStatement.{u} :=
  torsionEulerPoincareFormulaStatement_of_reductionInputs h.1 h.2.1 h.2.2

end Glue

end Langlands.Henniart.Laumon
