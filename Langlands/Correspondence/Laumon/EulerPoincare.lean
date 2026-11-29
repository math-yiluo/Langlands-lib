import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.BoundaryMonodromy
import Langlands.Correspondence.Laumon.Slopes
import Langlands.Correspondence.Laumon.FourierRealization
import Langlands.Correspondence.Laumon.CurveRiemannHurwitz

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Sheaves

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})

/-- The `i`-th cohomology sheaf of a bounded constructible complex, as an `ℓ`-adic sheaf. -/
def curveCohomologySheaf (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) :
    ProEtale.AdicSheaf ℓ X :=
  (ProEtale.adicSheafEquivCondensedMod ℓ X).inverse.obj
    ((DerivedCategory.homologyFunctor _ i).obj K.obj)

variable [IsIntegral X]

/-- The generic geometric point `Spec K(X)^alg → X`. -/
def genericGeometricPoint : Spec (.of (AlgebraicClosure X.functionField)) ⟶ X :=
  Spec.map (CommRingCat.ofHom (algebraMap X.functionField (AlgebraicClosure X.functionField))) ≫
    X.fromSpecStalk (genericPoint X)

/-- The generic geometric stalk `F_η̄` of an `ℓ`-adic sheaf. -/
def genericStalk (F : ProEtale.AdicSheaf ℓ X) : ModuleCat.{u + 1} (PadicAlgCl ℓ) :=
  (WeilCoefficients.toModuleCat ℓ).obj ((ProEtale.stalkFunctor ℓ (genericGeometricPoint X)).obj
    ((ProEtale.AdicSheaf.forget X).obj F))

/-- The signed generic rank. -/
def genericRank (K : Dᵇc(X)⟦Profinite.padicAlgClRingObj ℓ⟧) : ℤ :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
    (Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X (curveCohomologySheaf ℓ X K i)) : ℤ)

end Sheaves

section Place

variable (C : Scheme.{u}) [IsIntegral C] (W : C.Opens) [Nonempty W]
  (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField)))

/-- A **completion datum** at a place `Q` of `K(C)^sep` above a point of the affine open `W`:
a finite field `κ`, a dense valued embedding `ι₀` of the decomposition field `K_Q` into
`κ((t))`, an extension `ι` of it to the separable closures, and the induced isomorphism `φ`
of the absolute Galois group of `κ((t))` with the decomposition group `Gal(K(C)^sep/K_Q)`.
The clauses are those of `Langlands.Henniart.Laumon.PlaceCompletionStatement` that the Swan
conductor uses; that statement provides such a datum at every place above a closed point. -/
structure PlaceCompletionDatum where
  /-- The residue field of the completion. -/
  κ : Type u
  [field : Field κ]
  [finite : Finite κ]
  /-- The dense embedding of the decomposition field into `κ((t))`. -/
  ι₀ : placeDecompositionField C W Q →+* LaurentSeries κ
  /-- The extension of `ι₀` to separable closures. -/
  ι : SeparableClosure C.functionField →+* SeparableClosure (LaurentSeries κ)
  /-- The induced isomorphism of Galois groups. -/
  φ : Gal(SeparableClosure (LaurentSeries κ)/LaurentSeries κ) ≃ₜ*
    Gal(SeparableClosure C.functionField/placeDecompositionField C W Q)
  denseRange : DenseRange ι₀
  ι_eq : ∀ a : placeDecompositionField C W Q,
    ι a = algebraMap (LaurentSeries κ) (SeparableClosure (LaurentSeries κ)) (ι₀ a)
  ι_φ : ∀ σ a, ι (φ σ a) = σ (ι a)
  integral : ∀ b : integralClosure Γ(C, W) (SeparableClosure C.functionField),
    Langlands.LocalGalois.SepClosed.closureValuation (LaurentSeries κ)
        (SeparableClosure (LaurentSeries κ)) (ι b) ≤ 1 ∧
      (b ∈ Q ↔ Langlands.LocalGalois.SepClosed.closureValuation (LaurentSeries κ)
        (SeparableClosure (LaurentSeries κ)) (ι b) < 1)

attribute [instance] PlaceCompletionDatum.field PlaceCompletionDatum.finite

variable {C W Q}

/-- The Swan conductor `s(V)` of Laumon (2.1.2.5) of the local monodromy at `Q` of a lisse
sheaf `F` on `U`, computed with the completion datum `D`: `ladicSwan` of the boundary
monodromy `boundaryMonodromy C U ℓ W F Q`, along the isomorphism `φ⁻¹` of `D`. -/
def completionSwan (U : C.Opens) [Nonempty U] (ℓ : ℕ) [Fact ℓ.Prime] (F : ProEtale.LisseSheaf ℓ U)
    (D : PlaceCompletionDatum C W Q) : ℝ :=
  ladicSwan D.φ.symm.toMulEquiv.toMonoidHom (boundaryMonodromy C U ℓ W F Q)

end Place

section Point

variable (C : Scheme.{u}) [IsIntegral C]

set_option synthInstance.maxHeartbeats 400000 in
/-- The choices that compute a local invariant at a point `z` of `C`: an affine open `W ∋ z`, a
maximal ideal `Q` of the integral closure of `Γ(C, W)` in `K(C)^sep` above the prime of `z`
(a place of `K(C)^sep` above `z`), and a completion datum at `Q`. -/
structure PointCompletionChoice (z : C) where
  /-- The affine open neighbourhood. -/
  W : C.Opens
  [nonempty : Nonempty W]
  isAffineOpen : IsAffineOpen W
  mem : z ∈ W
  /-- The place above `z`. -/
  Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))
  isMaximal : Q.IsMaximal
  comap_eq : Q.comap (algebraMap Γ(C, W)
      (integralClosure Γ(C, W) (SeparableClosure C.functionField))) =
    (isAffineOpen.primeIdealOf ⟨z, mem⟩).asIdeal
  /-- The completion datum at `Q`. -/
  datum : PlaceCompletionDatum C W Q

attribute [instance] PointCompletionChoice.nonempty

variable (ℓ : ℕ) [Fact ℓ.Prime]

open scoped Classical in
/-- The Swan conductor `sw_z(F)` of a lisse sheaf `F` on a nonempty open `U` at a point `z`:
`completionSwan` for a chosen `PointCompletionChoice` at `z` (and `0` if there is none).
`LocalTermsStatement` states that the value does not depend on the choice. -/
def lissePointSwan (U : C.Opens) [Nonempty U] (F : ProEtale.LisseSheaf ℓ U) (z : C) : ℝ :=
  if h : Nonempty (PointCompletionChoice C z) then completionSwan U ℓ F h.some.datum else 0

open scoped Classical in
/-- The Swan conductor `sw_z(F)` of an `ℓ`-adic sheaf `F` on `C` at `z`: `lissePointSwan` of
the restriction of `F` to a chosen nonempty open `U` on which it is lisse (and `0` if there is
none). `LocalTermsStatement` states that the value does not depend on `U`. -/
def sheafSwan (F : ProEtale.AdicSheaf ℓ C) (z : C) : ℝ :=
  if h : ∃ U : C.Opens, Nonempty U ∧ ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj F) then
    haveI : Nonempty h.choose := h.choose_spec.1
    lissePointSwan C ℓ h.choose ⟨_, h.choose_spec.2⟩ z
  else 0

/-- The signed Swan term `s_z(K) = Σ_i (-1)^i sw_z(𝓗^i K)` of Laumon (2.2.1). -/
def localSwanTerm (K : Dᵇc(C)⟦Profinite.padicAlgClRingObj ℓ⟧) (z : C) : ℝ :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℝ) * sheafSwan C ℓ (curveCohomologySheaf ℓ C K i) z

end Point


section Lisse

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- A lisse `ℓ`-adic sheaf on `U`, viewed as a bounded constructible complex concentrated in
degree `0`. -/
def lisseComplex (U : Scheme.{u}) [CompactSpace U] [QuasiSeparatedSpace U]
    (F : ProEtale.LisseSheaf ℓ U) : Dᵇc(U)⟦Profinite.padicAlgClRingObj ℓ⟧ :=
  ⟨(DerivedCategory.singleFunctor _ 0).obj
      ((ProEtale.adicSheafEquivCondensedMod ℓ U).functor.obj F.obj),
    boundedConstructible_singleFunctor_zero_obj _ _
      F.property.isAdicConstructibleSheaf.isConstructibleModuleObject⟩

end Lisse

section Open

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))

/-- An open subscheme of `X`, as a scheme over `k`. -/
abbrev openOver (U : X.left.Opens) : Over (Spec (.of k)) := Over.mk (U.ι ≫ X.hom)

/-- The open immersion of `openOver X U` into `X`. -/
abbrev openOverHom (U : X.left.Opens) : openOver X U ⟶ X := Over.homMk U.ι

instance (U : X.left.Opens) : IsOpenImmersion (openOverHom X U).left :=
  inferInstanceAs (IsOpenImmersion U.ι)

instance [LocallyOfFiniteType X.hom] (U : X.left.Opens) : LocallyOfFiniteType (openOver X U).hom :=
  inferInstanceAs (LocallyOfFiniteType (U.ι ≫ X.hom))

instance [IsSeparated X.hom] (U : X.left.Opens) : IsSeparated (openOver X U).hom :=
  inferInstanceAs (IsSeparated (U.ι ≫ X.hom))

instance [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (U : X.left.Opens) :
    QuasiCompact (openOver X U).hom := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  have : TopologicalSpace.NoetherianSpace U := inferInstance
  exact inferInstanceAs (QuasiCompact (U.ι ≫ X.hom))

instance [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (U : X.left.Opens) : CompactSpace U :=
  QuasiCompact.compactSpace_of_compactSpace (openOver X U).hom

instance [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (U : X.left.Opens) :
    QuasiSeparatedSpace U := by
  have : IsLocallyNoetherian (openOver X U).left :=
    LocallyOfFiniteType.isLocallyNoetherian (openOver X U).hom
  have : IsNoetherian (openOver X U).left := {}
  exact inferInstanceAs (QuasiSeparatedSpace (openOver X U).left)

end Open

section Weil

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The dimension of the stalk at a closed point `z` of the `i`-th cohomology sheaf of the Weil
realization of `K` on the geometric fibre `X_k̄`: `dim_E (𝓗^i K)_z̄`. -/
def stalkDimension (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ)
    (z : X.left.finitePoints) : ℕ :=
  letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  Module.finrank (PadicAlgCl ℓ)
    (((WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj K)).stalk z).carrier

/-- The signed stalk rank `r_z(K) = Σ_i (-1)^i dim_E (𝓗^i K)_z̄`. -/
def stalkRank (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (z : X.left.finitePoints) : ℤ :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (stalkDimension k ℓ X K i z : ℤ)

/-- The dimension of the compactly supported cohomology `H^n_c(X_k̄, K)` of the Weil
realization of `K`. -/
def compactCohomologyDimension (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) : ℕ :=
  letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  letI : IsSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (IsSeparated X.hom)
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  letI : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
  Module.finrank (PadicAlgCl ℓ)
    (((weilRealization k ℓ X).obj K).compactlySupportedCohomology n).carrier

/-- The compact-support Euler characteristic `χ_c(X_k̄, K) = Σ_n (-1)^n dim_E H^n_c(X_k̄, K)`. -/
def compactEulerCharacteristic (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) : ℤ :=
  ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * (compactCohomologyDimension k ℓ X K n : ℤ)

variable [IsIntegral X.left]

/-- The total conductor `a_z(K) = r(K) + s_z(K) - r_z(K)`. -/
def totalConductor (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (z : X.left.finitePoints) :
    ℝ :=
  genericRank ℓ X.left K + localSwanTerm X.left ℓ K z - stalkRank k ℓ X K z

end Weil


section ZeroExtension

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The extension by zero `j_!F` of a lisse sheaf `F` on an open `U ⊆ X`, as a bounded
constructible complex on `X` concentrated in degree `0`. -/
def zeroExtendedLisse (U : X.left.Opens) (F : ProEtale.LisseSheaf ℓ U) :
    Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧ :=
  (boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
    (openOverHom X U)).obj (lisseComplex ℓ U F)

end ZeroExtension

section Rank

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The rank of a lisse sheaf on an integral scheme: the dimension of its generic geometric
stalk. -/
def lisseRank (Y : Scheme.{u}) [IsIntegral Y] (F : ProEtale.LisseSheaf ℓ Y) : ℕ :=
  Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ Y F.obj)

end Rank

set_option synthInstance.maxHeartbeats 400000 in
/-- **The local terms are well defined** (Laumon (2.2.1), pp. 155–156; Raynaud 1965, §3).
For a constructible complex `K` on a smooth curve `X` over a finite field: the generic geometric
stalks of its cohomology sheaves are finite-dimensional, the signed sums defining `r(K)`,
`s_z(K)`, `r_z(K)` and `χ_c(X, K)` have finitely many nonzero terms, every cohomology sheaf is
lisse on a dense open, the Swan conductor of a lisse sheaf at a closed point is the one computed
with any affine neighbourhood, any place of `K(X)^sep` above the point and any completion datum
at that place (and such a datum exists), the Swan term of a sheaf is computed on any dense open
where it is lisse, and on an open where all cohomology sheaves are lisse `r_z(K) = r(K)` and
`s_z(K) = 0`; in particular `a_z(K) ≠ 0` for only finitely many closed points `z`. -/
def LocalTermsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left],
    (∀ (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ),
      FiniteDimensional (PadicAlgCl ℓ)
        (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K i))) ∧
    (∀ K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧,
      (Function.support fun i : ℤ ↦ Module.finrank (PadicAlgCl ℓ)
        (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K i))).Finite ∧
      (∀ z : X.left, (Function.support fun i : ℤ ↦
        sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left K i) z).Finite) ∧
      (∀ z : X.left.finitePoints,
        (Function.support fun i : ℤ ↦ stalkDimension k ℓ X K i z).Finite) ∧
      (Function.support fun n : ℤ ↦ compactCohomologyDimension k ℓ X K n).Finite ∧
      (∀ i : ℤ, ∃ U : X.left.Opens, Nonempty U ∧
        ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i))) ∧
      (∀ (i : ℤ) (U : X.left.Opens) [Nonempty U]
        (hU : ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)))
        (z : X.left), sheafSwan X.left ℓ (curveCohomologySheaf ℓ X.left K i) z =
          lissePointSwan X.left ℓ U ⟨_, hU⟩ z) ∧
      (∀ (U : X.left.Opens) [Nonempty U],
        (∀ i : ℤ, ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i))) →
        ∀ z : X.left.finitePoints, z.1 ∈ U →
          stalkRank k ℓ X K z = genericRank ℓ X.left K ∧ localSwanTerm X.left ℓ K z = 0) ∧
      {z : X.left.finitePoints | totalConductor k ℓ X K z ≠ 0}.Finite) ∧
    ∀ (U : X.left.Opens) [Nonempty U] (F : ProEtale.LisseSheaf ℓ U) (z : X.left),
      z ∈ X.left.finitePoints → Nonempty (PointCompletionChoice X.left z) ∧
        ∀ c : PointCompletionChoice X.left z,
          lissePointSwan X.left ℓ U F z = completionSwan U ℓ F c.datum

/-- **Local terms of an extension by zero** (Laumon (2.2.1), p. 156, the boundary terms of
(2.2.1.2)). Let `F` be a lisse sheaf on a dense open `U` of a smooth curve `X` over a finite
field and `j : U → X` the inclusion. Then `r(j_!F) = rank F`; at a closed point `z ∈ U`,
`r_z(j_!F) = rank F` and `s_z(j_!F) = a_z(j_!F) = 0`; at a closed point `z ∉ U`, `r_z(j_!F) = 0`,
`s_z(j_!F) = sw_z(F)` and `a_z(j_!F) = rank F + sw_z(F)`; and `χ_c(X, j_!F) = χ_c(U, F)`. -/
def ZeroExtensionLocalTermsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left] (U : X.left.Opens) [Nonempty U]
    (F : ProEtale.LisseSheaf ℓ U),
    genericRank ℓ X.left (zeroExtendedLisse k ℓ X U F) = lisseRank ℓ U F ∧
    (∀ z : X.left.finitePoints, z.1 ∈ U →
      stalkRank k ℓ X (zeroExtendedLisse k ℓ X U F) z = lisseRank ℓ U F ∧
        localSwanTerm X.left ℓ (zeroExtendedLisse k ℓ X U F) z = 0 ∧
        totalConductor k ℓ X (zeroExtendedLisse k ℓ X U F) z = 0) ∧
    (∀ z : X.left.finitePoints, z.1 ∉ U →
      stalkRank k ℓ X (zeroExtendedLisse k ℓ X U F) z = 0 ∧
        localSwanTerm X.left ℓ (zeroExtendedLisse k ℓ X U F) z = lissePointSwan X.left ℓ U F z ∧
        totalConductor k ℓ X (zeroExtendedLisse k ℓ X U F) z =
          lisseRank ℓ U F + lissePointSwan X.left ℓ U F z) ∧
    compactEulerCharacteristic k ℓ X (zeroExtendedLisse k ℓ X U F) =
      compactEulerCharacteristic k ℓ (openOver X U) (lisseComplex ℓ U F)

section Torsion

variable (Λ : Type (u + 1)) [Field Λ]

/-- The constant étale sheaf `Λ_Y` of `Λ`-modules on `Y`. -/
abbrev constantTorsionSheaf (Y : Scheme.{u}) : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ) :=
  (constantSheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj (ModuleCat.of Λ Λ)

instance {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [HasCompactification f] :
    HasCompactification f.geometricFiberToAlgebraicClosure :=
  HasCompactification.pullback_snd _ _

/-- The compactly supported cohomology `H^i_c(Y_k̄, G)` of an étale sheaf of `Λ`-modules `G` on a
`k`-scheme `Y`: the étale compactly supported cohomology of the pullback of `G` to the geometric
fibre `Y_k̄ = Y ×_k k̄`, along its structure morphism to `Spec k̄`. -/
def torsionCompactCohomology {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))
    [HasCompactification f] (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (i : ℤ) :
    ModuleCat.{u + 1} Λ :=
  (Etale.compactlySupportedCohomology (ModuleCat.{u + 1} Λ) f.geometricFiberToAlgebraicClosure
    i).obj ((DerivedCategory.singleFunctor _ 0).obj
      ((Etale.upperStar (ModuleCat.{u + 1} Λ) f.geometricFiberProj).obj G))

/-- The compact-support Euler characteristic `χ_c(Y_k̄, G) = Σ_i (-1)^i dim_Λ H^i_c(Y_k̄, G)`
with finite coefficients. -/
def torsionCompactEulerCharacteristic {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [HasCompactification f]
    (G : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)) : ℤ :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank Λ (torsionCompactCohomology Λ f G i) : ℤ)

end Torsion

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Euler characteristic of a curve with constant coefficients** (Raynaud 1965, Part I,
p. 129: `χ(C, ℤ/nℤ) = χ(C) = 2 - 2g` for `n` prime to `p`, used in the proof of Lemma 1,
pp. 133–134; ℓ-adically `H^0 = H^2 = ℤ_ℓ` and `H^1 = T_ℓ J`, of rank `2g`, p. 136). Let `X` be
a proper smooth geometrically connected curve of genus `g` over a finite field `k`. For every
finite field `Λ` of characteristic different from that of `k`, the groups `H^i(X_k̄, Λ)` are
finite-dimensional, finitely many are nonzero and `χ(X_k̄, Λ) = 2 - 2g`; and for every prime
`ℓ ≠ p`, finitely many `H^n(X_k̄, ℚ̄_ℓ)` are nonzero and `χ(X_k̄, ℚ̄_ℓ) = 2 - 2g`. -/
def CurveConstantEulerCharacteristicStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom],
    (∀ (Λ : Type (u + 1)) [Field Λ] [Finite Λ], ringChar Λ ≠ ringChar k →
      (∀ i : ℤ, FiniteDimensional Λ
        (torsionCompactCohomology Λ X.hom (constantTorsionSheaf Λ X.left) i)) ∧
      (Function.support fun i : ℤ ↦ Module.finrank Λ
        (torsionCompactCohomology Λ X.hom (constantTorsionSheaf Λ X.left) i)).Finite ∧
      torsionCompactEulerCharacteristic Λ X.hom (constantTorsionSheaf Λ X.left) =
        2 - 2 * (X.hom.genus : ℤ)) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)],
      (Function.support fun n : ℤ ↦
        compactCohomologyDimension k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧))
          n).Finite ∧
      compactEulerCharacteristic k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) =
        2 - 2 * (X.hom.genus : ℤ)

section FixedPoint

variable {C : Scheme.{u}}

/-- The endomorphism `σ^♯ : 𝒪_{C,x} → 𝒪_{C,x}` of the local ring at a point `x` fixed by an
endomorphism `σ` of `C`: the identification `𝒪_{C,x} = 𝒪_{C,σ(x)}` followed by the stalk map of
`σ` at `x`. -/
def fixedPointStalkMap (σ : C ⟶ C) {x : C} (hx : σ x = x) :
    C.presheaf.stalk x ⟶ C.presheaf.stalk x :=
  C.presheaf.stalkSpecializes (specializes_of_eq hx) ≫ σ.stalkMap x

open scoped Classical in
/-- The **fixed-point multiplicity** `i_x(σ)` of an endomorphism `σ` of `C` at a point `x`: if
`σ(x) = x`, the length of the `𝒪_{C,x}`-module `𝒪_{C,x} / (σ^♯ a - a : a ∈ 𝒪_{C,x})`, the local
ring at `x` of the fixed subscheme of `σ` (the intersection of the graph of `σ` with the
diagonal); `0` if `σ(x) ≠ x`. At a fixed closed point of a curve over an algebraically closed
field this is `v_x(σ^♯ t - t)` for a uniformizer `t`, the lower ramification multiplicity
`i_G(σ)` of Serre, *Local Fields*, IV §1, p. 62. -/
def fixedPointMultiplicity (σ : C ⟶ C) (x : C) : ℕ∞ :=
  if hx : σ x = x then
    Module.length (C.presheaf.stalk x) (C.presheaf.stalk x ⧸
      Ideal.span (Set.range fun a : C.presheaf.stalk x ↦ (fixedPointStalkMap σ hx).hom a - a))
  else 0

end FixedPoint

set_option synthInstance.maxHeartbeats 400000 in
/-- **The local terms of an automorphism of a curve are the fixed-point multiplicities**
(Raynaud 1965, §4, p. 136, the remark after formula (4); Serre, *Local Fields*, IV §1, p. 62).
Let `C` be a proper smooth integral curve over an algebraically closed field `k` of characteristic
`p ≠ ℓ` and `σ ≠ 1` an automorphism of `C` over `k`. Consider the graph correspondence
`(C, 𝟙, σ)` of the constant complex `ℚ̄_ℓ` with its canonical coefficient map
`σ^* ℚ̄_ℓ ≅ ℚ̄_ℓ`, and any presentation `F` of its fixed locus. Then the fixed points of `σ` with
positive multiplicity are finite in number and are exactly the points of `F`, the
multiplicity at a closed fixed point is `v_x(σ^♯ t - t)` for any uniformizer `t` at `x`, and the
local term of the trace class on any open and closed part `B` of the fixed locus is the sum of
the multiplicities `i_x(σ)` over the points `x` of `B`. -/
def CurveAutomorphismLocalTermStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (C : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 C.hom]
    [IsProper C.hom] [IsIntegral C.left] (σ : C ≅ C), σ.hom ≠ 𝟙 C →
    {x : C.left | σ.hom.left x = x ∧ fixedPointMultiplicity σ.hom.left x ≠ 0}.Finite ∧
    (∀ x : C.left, σ.hom.left x = x → fixedPointMultiplicity σ.hom.left x ≠ ⊤) ∧
    (∀ (x : C.left) (hx : σ.hom.left x = x), IsClosed {x} →
      ∀ t : C.left.presheaf.stalk x, IsLocalRing.maximalIdeal _ = Ideal.span {t} →
        fixedPointMultiplicity σ.hom.left x = Module.length (C.left.presheaf.stalk x)
          (C.left.presheaf.stalk x ⧸
            Ideal.span {(fixedPointStalkMap σ.hom.left hx).hom t - t})) ∧
    ∀ (F : (Correspondence.ofGraph (𝟙_ (Dᵇc(C.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) σ.hom
        (Functor.Monoidal.εIso
          (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ σ.hom)).inv).FixedLocus),
      (∀ x : C.left, x ∈ Set.range F.ι.left.base ↔
        σ.hom.left x = x ∧ fixedPointMultiplicity σ.hom.left x ≠ 0) ∧
      ∀ (B : Over (Spec (.of k))) [QuasiCompact B.hom] [IsProper B.hom] (j : B ⟶ F.F)
        [IsOpenImmersion j.left] [IsClosedImmersion j.left],
        ((Correspondence.ofGraph (𝟙_ (Dᵇc(C.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) σ.hom
          (Functor.Monoidal.εIso (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
            σ.hom)).inv).traceClass F).localTerm j =
          ((∑ᶠ x ∈ Set.range (j ≫ F.ι).left.base,
            (fixedPointMultiplicity σ.hom.left x).toNat : ℕ) :
              End (𝟙_ (Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)))

set_option synthInstance.maxHeartbeats 400000 in
/-- **Ranks, Swan terms and conductors of a finite pushforward** (Raynaud 1965, §1, Prop. 1 (c),
p. 131, and §4, Lemmes 1–2, pp. 133–135, with the formulas (3)–(4), pp. 135–136; Serre, *Local
Fields*, VI §2, Prop. 4 and its corollary, p. 101). Let `f : Y → X` be a finite morphism of
smooth integral curves over a finite field `k` with separable extension of function fields, of
degree `n`, and
`K` a constructible complex on `Y`. With `δ_y` the different exponent and `e_y` the ramification
index at `y`, and `deg` the degree over `k` of a closed point, for every closed point `x` of `X`
(sums over the closed points `y` of `Y` above `x`):
`r(f_*K) = n r(K)`; `deg x · r_x(f_*K) = Σ_y deg y · r_y(K)`;
`deg x · s_x(f_*K) = Σ_y deg y · (s_y(K) + (δ_y + 1 - e_y) r(K))`;
`deg x · a_x(f_*K) = Σ_y deg y · (a_y(K) + δ_y r(K))`; and `χ_c(X_k̄, f_*K) = χ_c(Y_k̄, K)`.
If moreover `X` is proper, `χ_c(Y_k̄, ℚ̄_ℓ) = n χ_c(X_k̄, ℚ̄_ℓ) - Σ_y deg y · δ_y` (the
Riemann–Hurwitz formula). Here `f_* = f_!` since `f` is finite. -/
def FinitePushforwardConductorStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (_ : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField),
    haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    let n : ℕ := Module.finrank X.left.functionField Y.left.functionField
    (∀ K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧,
      genericRank ℓ X.left ((boundedConstructibleLowerShriek ℓ f).obj K) =
        n * genericRank ℓ Y.left K ∧
      (∀ x : X.left.finitePoints,
        ((X.hom.degreeOver x.1 : ℤ) *
            stalkRank k ℓ X ((boundedConstructibleLowerShriek ℓ f).obj K) x =
          ∑ᶠ (y : Y.left.finitePoints) (_ : f.left y.1 = x.1),
            (Y.hom.degreeOver y.1 : ℤ) * stalkRank k ℓ Y K y) ∧
        ((X.hom.degreeOver x.1 : ℝ) *
            localSwanTerm X.left ℓ ((boundedConstructibleLowerShriek ℓ f).obj K) x =
          ∑ᶠ (y : Y.left.finitePoints) (_ : f.left y.1 = x.1), (Y.hom.degreeOver y.1 : ℝ) *
            (localSwanTerm Y.left ℓ K y + ((curveDifferentExponent f.left y.1 : ℤ) + 1 -
              f.left.ramificationIndex y.1 : ℤ) * genericRank ℓ Y.left K)) ∧
        ((X.hom.degreeOver x.1 : ℝ) *
            totalConductor k ℓ X ((boundedConstructibleLowerShriek ℓ f).obj K) x =
          ∑ᶠ (y : Y.left.finitePoints) (_ : f.left y.1 = x.1), (Y.hom.degreeOver y.1 : ℝ) *
            (totalConductor k ℓ Y K y +
              (curveDifferentExponent f.left y.1 : ℝ) * genericRank ℓ Y.left K))) ∧
      compactEulerCharacteristic k ℓ X ((boundedConstructibleLowerShriek ℓ f).obj K) =
        compactEulerCharacteristic k ℓ Y K) ∧
    (IsProper X.hom →
      (Function.support fun y : Y.left.finitePoints ↦ curveDifferentExponent f.left y.1).Finite ∧
      compactEulerCharacteristic k ℓ Y (𝟙_ (Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) =
        n * compactEulerCharacteristic k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) -
          ∑ᶠ y : Y.left.finitePoints,
            (Y.hom.degreeOver y.1 : ℤ) * (curveDifferentExponent f.left y.1 : ℤ))

section TorsionLocalTerms

variable (Λ : Type (u + 1)) [Field Λ] {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U]

/-- The geometric generic point `Spec K(C)^sep → U` of a nonempty open `U` of an integral
scheme `C`. -/
def curveGeometricGenericPoint : Spec (.of (SeparableClosure C.functionField)) ⟶ U :=
  Spec.map (CommRingCat.ofHom (algebraMap C.functionField (SeparableClosure C.functionField))) ≫
    curveGenericPoint C U

/-- The rank of an étale sheaf `F` of `Λ`-modules on `U`: the dimension over `Λ` of its stalk at
the geometric generic point. -/
def torsionGenericRank (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) : ℕ :=
  Module.finrank Λ
    (((Scheme.pointSmallEtale (curveGeometricGenericPoint U)).sheafFiber
      (A := ModuleCat.{u + 1} Λ)).obj F)

variable {U} {W : C.Opens} [Nonempty W]
  {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}

/-- The local Galois module at the place `Q` of an étale sheaf `F` of `Λ`-modules on `U`: the
fibre of the pullback of `F` to the punctured henselian neighbourhood `Spec K_Q → U` at the
geometric point `Spec K(C)^sep → Spec K_Q`, with its action of `Gal(K(C)^sep / K_Q)`, as an
abelian group. -/
def torsionBoundaryModule (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) :
    Action AddCommGrpCat.{u + 1}
      Gal(SeparableClosure C.functionField/placeDecompositionField C W Q) :=
  ((Scheme.galoisPoint (placeDecompositionField C W Q)
      (SeparableClosure C.functionField)).sheafFiberAction (Scheme.galoisPointAct _ _)).obj
    ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
      ((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F))

/-- The Swan conductor of the local Galois module at `Q` of an étale sheaf `F` of modules over a
finite field `Λ`, computed with the completion datum `D`:
`sw(M) = ∫_0^∞ dim_Λ (M / M^{G^u}) du`, where `G^u` is the upper ramification group of
`κ((t))` acting on `M` through the isomorphism `φ` of `D`, and `dim_Λ (M / M^{G^u})` is written
`log_{|Λ|} (|M| / |M^{G^u}|)`. -/
def torsionCompletionSwan (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (D : PlaceCompletionDatum C W Q) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), Real.logb (Nat.card Λ)
    ((Nat.card (torsionBoundaryModule Λ F Q).V : ℝ) /
      Nat.card {m : (torsionBoundaryModule Λ F Q).V //
        ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
          (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ)) v,
          ((torsionBoundaryModule Λ F Q).ρ (D.φ g)).asHom.hom m = m})

variable (U) in
open scoped Classical in
/-- The Swan conductor `sw_z(F)` at a point `z` of an étale sheaf `F` of modules over a finite
field on a nonempty open `U`: `torsionCompletionSwan` for a chosen `PointCompletionChoice` at
`z` (and `0` if there is none). `TorsionEulerPoincareStatement` states that the value does not
depend on the choice. -/
def torsionPointSwan (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) (z : C) : ℝ :=
  if h : Nonempty (PointCompletionChoice C z) then torsionCompletionSwan Λ F h.some.datum else 0

end TorsionLocalTerms

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Grothendieck–Ogg–Shafarevich formula with finite coefficients** (Raynaud 1965, §3,
Théorème 1 and its form (2 ter), p. 133, proved in §4, pp. 133–137). Let `X` be a proper smooth
integral curve over a finite field `k`, `U ⊆ X` a nonempty open, `Λ` a finite field of
characteristic different from that of `k`, and `F` a finite locally constant étale sheaf of
`Λ`-modules on `U`. Then the cohomology groups `H^i_c(U_k̄, F)` are finite-dimensional, only
finitely many are nonzero, the Swan conductor of `F` at each closed point `z ∉ U` is the one
computed with any completion choice at `z` (and such a choice exists), and
`χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, Λ) - Σ_{z ∉ U} deg(z) · sw_z(F)`. -/
def TorsionEulerPoincareStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
    (U : X.left.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ] [Finite Λ],
    ringChar Λ ≠ ringChar k →
    ∀ (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
      [Scheme.IsFiniteLocallyConstantSheaf F],
      (∀ i : ℤ, FiniteDimensional Λ (torsionCompactCohomology Λ (openOver X U).hom F i)) ∧
      (Function.support fun i : ℤ ↦
        Module.finrank Λ (torsionCompactCohomology Λ (openOver X U).hom F i)).Finite ∧
      (∀ z : X.left.finitePoints, z.1 ∉ U → Nonempty (PointCompletionChoice X.left z) ∧
        ∀ c : PointCompletionChoice X.left z,
          torsionPointSwan Λ U F z = torsionCompletionSwan Λ F c.datum) ∧
      ((torsionCompactEulerCharacteristic Λ (openOver X U).hom F : ℝ) =
        (torsionGenericRank Λ U F : ℝ) *
            torsionCompactEulerCharacteristic Λ (openOver X U).hom (constantTorsionSheaf Λ U) -
          ∑ᶠ (z : X.left.finitePoints) (_ : z.1 ∉ U),
            (X.hom.degreeOver z.1 : ℝ) * torsionPointSwan Λ U F z)

set_option synthInstance.maxHeartbeats 400000 in
/-- **The Grothendieck–Ogg–Shafarevich formula, ℓ-adic form** (Laumon (2.2.1.2), p. 156;
Raynaud 1965, §3, Théorème 1, p. 133). Let `X` be a proper smooth integral curve over a finite
field `k` and `ℓ` a prime different from its characteristic.

1. For a lisse sheaf `F` on a nonempty open `U ⊆ X`,
   `χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, ℚ̄_ℓ) - Σ_{z ∉ U} deg(z) · sw_z(F)`.
2. For a constructible complex `K` on `X`,
   `χ(X_k̄, K) = r(K) · χ(X_k̄, ℚ̄_ℓ) - Σ_z deg(z) · a_z(K)`, the sum over the closed points. -/
def AdicEulerPoincareStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [IsIntegral X.left],
    (∀ (U : X.left.Opens) [Nonempty U] (F : ProEtale.LisseSheaf ℓ U),
      (compactEulerCharacteristic k ℓ (openOver X U) (lisseComplex ℓ U F) : ℝ) =
        (lisseRank ℓ U F : ℝ) * compactEulerCharacteristic k ℓ (openOver X U)
            (𝟙_ (Dᵇc((openOver X U).left)⟦Profinite.padicAlgClRingObj ℓ⟧)) -
          ∑ᶠ (z : X.left.finitePoints) (_ : z.1 ∉ U),
            (X.hom.degreeOver z.1 : ℝ) * lissePointSwan X.left ℓ U F z) ∧
    ∀ K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧,
      (compactEulerCharacteristic k ℓ X K : ℝ) =
        (genericRank ℓ X.left K : ℝ) *
            compactEulerCharacteristic k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) -
          ∑ᶠ z : X.left.finitePoints, (X.hom.degreeOver z.1 : ℝ) * totalConductor k ℓ X K z

end Langlands.Henniart.Laumon
