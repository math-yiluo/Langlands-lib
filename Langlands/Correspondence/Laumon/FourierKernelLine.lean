import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierStalkEulerProof
import Langlands.Correspondence.Laumon.FourierFibreProof
import Langlands.Correspondence.Laumon.CondensedLisseVanishing
import WeilConjectures.AlgebraicGeometry.FourierKernelLisse
import WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisseQuotients
import WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelUpperStarComp
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseLocallyFree
import WeilConjectures.SixFunctors.ProEtale.Adic.AlgClosedField

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.ProEtale

variable {ℓ : ℕ} [Fact ℓ.Prime]

local notation "Λ[" X "]" => condensedRingObj (Profinite.padicAlgClRingObj ℓ) X

/-- A module object over `Λ_X` that becomes the regular module on the pieces of a pro-étale
cover is locally free. -/
theorem isLocallyFree_of_cover_regular {X : Scheme.{u}}
    {M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) Λ[X]}
    (U : Scheme.Cover.{u} Scheme.proetalePrecoverage X)
    (hU : ∀ i : U.I₀, Nonempty ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ)
      (U.f i)).obj M ≅ Mod.regular Λ[U.X i])) :
    IsLocallyFree Λ[X] M := by
  apply (isLocallyFree_iff _).2
  refine ⟨U, fun i ↦ ⟨1, ?_⟩⟩
  exact ⟨(hU i).some ≪≫ (biproductUniqueIso (fun _ : Fin 1 ↦ Mod.regular Λ[U.X i])).symm⟩

/-- The `ℓ`-adic sheaf of a module object over `Λ_X` that is pro-étale locally the regular
module has a line as stalk at every geometric point lying over one of the pieces of the
cover. -/
theorem finrank_geometricStalkFunctor_inverse_obj_comp_of_iso_regular {X V : Scheme.{u}}
    (f : V ⟶ X) {M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) Λ[X]}
    (e : (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) f).obj M ≅ Mod.regular Λ[V])
    {K : Type u} [Field K] (s : Spec (.of K) ⟶ V) :
    Module.finrank (PadicAlgCl ℓ) ((WeilCoefficients.toModuleCat ℓ).obj
      ((geometricStalkFunctor ℓ (s ≫ f)).obj
        ((adicSheafEquivCondensedMod ℓ X).inverse.obj M))) = 1 := by
  rw [← finrank_geometricStalkFunctor_upperStar]
  let e' : (f)^*ᵃ[ℓ].obj ((adicSheafEquivCondensedMod ℓ X).inverse.obj M) ≅ AdicSheaf.unit ℓ V :=
    ((upperStarCondensedModInverseIso ℓ f).app M).symm ≪≫
      (adicSheafEquivCondensedMod ℓ V).inverse.mapIso e ≪≫
      ((adicSheafEquivCondensedMod ℓ V).inverse.mapIso
        (adicSheafEquivCondensedModUnitIso ℓ V)).symm ≪≫
      ((adicSheafEquivCondensedMod ℓ V).unitIso.app _).symm
  rw [← finrank_geometricStalkFunctor_unit (l := ℓ) s]
  exact ((WeilCoefficients.toModuleCat ℓ).mapIso
    ((geometricStalkFunctor ℓ s).mapIso e')).toLinearEquiv.finrank_eq

/-- On an irreducible scheme, the `ℓ`-adic sheaf of a module object over `Λ_X` that is pro-étale
locally the regular module has a line as stalk at every geometric point with algebraically
closed residue field. -/
theorem finrank_geometricStalkFunctor_inverse_obj_of_cover_regular {X : Scheme.{u}}
    [IrreducibleSpace X]
    {M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) Λ[X]}
    (U : Scheme.Cover.{u} Scheme.proetalePrecoverage X)
    (hU : ∀ i : U.I₀, Nonempty ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ)
      (U.f i)).obj M ≅ Mod.regular Λ[U.X i]))
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X) :
    Module.finrank (PadicAlgCl ℓ) ((WeilCoefficients.toModuleCat ℓ).obj
      ((geometricStalkFunctor ℓ s).obj ((adicSheafEquivCondensedMod ℓ X).inverse.obj M))) = 1 := by
  have hL := isAdicLisseSheaf_inverse_obj_of_isLocallyFree (l := ℓ)
    (isLocallyFree_of_cover_regular U hU)
  have hJ : Scheme.JointlySurjective (Scheme.precoverage @WeaklyEtale) :=
    Scheme.instJointlySurjectivePrecoverage
  obtain ⟨-, -, ⟨i⟩, y, -⟩ := hJ.exists_eq U.presieve₀
    (Scheme.propQCPrecoverage_le_precoverage _ U.mem₀) (s (IsLocalRing.closedPoint K))
  let s' : Spec (.of (AlgebraicClosure ((U.X i).residueField y))) ⟶ U.X i :=
    Spec.map (CommRingCat.ofHom (algebraMap ((U.X i).residueField y)
      (AlgebraicClosure ((U.X i).residueField y)))) ≫ (U.X i).fromSpecResidueField y
  rw [hL.finrank_geometricStalkFunctor_eq s (s' ≫ U.f i)]
  exact finrank_geometricStalkFunctor_inverse_obj_comp_of_iso_regular (U.f i) (hU i).some s'

/-- On an irreducible scheme, a module object over `Λ_X` that is pro-étale locally the regular
module pulls back to the unit along every point with values in an algebraically closed field. -/
theorem nonempty_upperStar_iso_unit_of_cover_regular {X : Scheme.{u}} [IrreducibleSpace X]
    {M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) Λ[X]}
    (U : Scheme.Cover.{u} Scheme.proetalePrecoverage X)
    (hU : ∀ i : U.I₀, Nonempty ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ)
      (U.f i)).obj M ≅ Mod.regular Λ[U.X i]))
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X) :
    Nonempty ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) s).obj M ≅ 𝟙_ _) := by
  have hL := isAdicLisseSheaf_inverse_obj_of_isLocallyFree (l := ℓ)
    (isLocallyFree_of_cover_regular U hU)
  obtain ⟨n, ⟨f⟩⟩ := (hL.upperStar s).exists_iso_biproduct_of_isAlgClosed
  have hn : n = 1 := by
    rw [← finrank_geometricStalkFunctor_of_iso s f]
    exact finrank_geometricStalkFunctor_inverse_obj_of_cover_regular U hU s
  subst hn
  let E := adicSheafEquivCondensedMod ℓ (Spec (.of K))
  exact ⟨(E.counitIso.app _).symm ≪≫
    E.functor.mapIso ((upperStarCondensedModInverseIso ℓ s).app M ≪≫ f ≪≫
      biproductUniqueIso (fun _ : Fin 1 ↦ AdicSheaf.unit ℓ (Spec (.of K)))) ≪≫
    adicSheafEquivCondensedModUnitIso ℓ (Spec (.of K))⟩

end AlgebraicGeometry.ProEtale

namespace Langlands.Henniart.Laumon

section ArtinSchreier

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]

local notation "𝐐" => Profinite.padicAlgClRingObj ℓ

/-- The Artin–Schreier sheaf `Lψ(f)` of a global function `f` on a scheme `X` over `k` becomes
the regular module on the pieces of a pro-étale cover. -/
theorem exists_cover_condensedArtinSchreierSheafOf_iso_regular (X : Scheme.{u})
    [X.Over (Spec (.of k))] (ψ : AddChar k (PadicAlgCl ℓ)) (f : Γ(X, ⊤)) :
    ∃ U : Scheme.Cover.{u} Scheme.proetalePrecoverage X, ∀ i : U.I₀,
      Nonempty ((CondensedRing.upperStar 𝐐 (U.f i)).obj
        (condensedArtinSchreierSheafOf 𝐐 k X (condensedFourierCharacter k ℓ ψ) f) ≅
          Mod.regular (condensedRingObj 𝐐 (U.X i))) := by
  have hcard : IsUnit (Fintype.card k : MonObj.Γ 𝐐) := by
    have hn : (Fintype.card k : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simpa using (isUnit_iff_ne_zero.2 hn).map (Profinite.PadicAlgCl.constRingHom.{u} ℓ)
  have hΛ : CondensedRing.IsAdmissibleCoefficient 𝐐 :=
    ⟨ℓ, inferInstance, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Iso.refl _⟩))))⟩
  exact (Etale.prop_kernel_lisse.2.2.2 𝐐 k hcard hΛ X
    (condensedFourierCharacter k ℓ ψ) (condensedFourierCharacter k ℓ ψ) f).2.1

/-- The Artin–Schreier sheaf `Lψ(f)` of a global function `f` on a scheme over `k` is flat: the
inverse character gives its tensor inverse. -/
theorem condensedArtinSchreierSheafOf_flat (X : Scheme.{u}) [X.Over (Spec (.of k))]
    (ψ : AddChar k (PadicAlgCl ℓ)) (f : Γ(X, ⊤)) :
    ObjectProperty.flat
      (condensedArtinSchreierSheafOf 𝐐 k X (condensedFourierCharacter k ℓ ψ) f) := by
  have hcard : IsUnit (Fintype.card k : MonObj.Γ 𝐐) := by
    have hn : (Fintype.card k : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simpa using (isUnit_iff_ne_zero.2 hn).map (Profinite.PadicAlgCl.constRingHom.{u} ℓ)
  have hΛ : CondensedRing.IsAdmissibleCoefficient 𝐐 :=
    ⟨ℓ, inferInstance, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Iso.refl _⟩))))⟩
  obtain ⟨e⟩ := (Etale.prop_kernel_lisse.2.2.2 𝐐 k hcard hΛ X
    (condensedFourierCharacter k ℓ ψ) (condensedFourierCharacter k ℓ ψ) f).2.2.2.1
  exact ObjectProperty.flat_of_tensorIso e

/-- The `ℓ`-adic sheaf of the Artin–Schreier sheaf `Lψ(f)` is lisse. -/
theorem isAdicLisseSheaf_condensedArtinSchreierSheafOf (X : Scheme.{u})
    [X.Over (Spec (.of k))] (ψ : AddChar k (PadicAlgCl ℓ)) (f : Γ(X, ⊤)) :
    IsAdicLisseSheaf ((adicSheafEquivCondensedMod ℓ X).inverse.obj
      (condensedArtinSchreierSheafOf 𝐐 k X (condensedFourierCharacter k ℓ ψ) f)) := by
  obtain ⟨U, hU⟩ := exists_cover_condensedArtinSchreierSheafOf_iso_regular X ψ f
  exact isAdicLisseSheaf_inverse_obj_of_isLocallyFree (isLocallyFree_of_cover_regular U hU)

/-- On an irreducible scheme over `k`, the `ℓ`-adic sheaf of the Artin–Schreier sheaf `Lψ(f)` has
rank one: its stalk at every geometric point with algebraically closed residue field is a
line. -/
theorem finrank_geometricStalkFunctor_condensedArtinSchreierSheafOf (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IrreducibleSpace X] (ψ : AddChar k (PadicAlgCl ℓ)) (f : Γ(X, ⊤))
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X) :
    Module.finrank (PadicAlgCl ℓ) ((WeilCoefficients.toModuleCat ℓ).obj
      ((geometricStalkFunctor ℓ s).obj ((adicSheafEquivCondensedMod ℓ X).inverse.obj
        (condensedArtinSchreierSheafOf 𝐐 k X (condensedFourierCharacter k ℓ ψ) f)))) = 1 := by
  obtain ⟨U, hU⟩ := exists_cover_condensedArtinSchreierSheafOf_iso_regular X ψ f
  exact finrank_geometricStalkFunctor_inverse_obj_of_cover_regular U hU s

/-- On an irreducible scheme over `k`, the Artin–Schreier sheaf `Lψ(f)` pulls back to the unit
along every point with values in an algebraically closed field. -/
theorem nonempty_upperStar_condensedArtinSchreierSheafOf_iso_unit (X : Scheme.{u})
    [X.Over (Spec (.of k))] [IrreducibleSpace X] (ψ : AddChar k (PadicAlgCl ℓ)) (f : Γ(X, ⊤))
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X) :
    Nonempty ((CondensedRing.upperStar 𝐐 s).obj
      (condensedArtinSchreierSheafOf 𝐐 k X (condensedFourierCharacter k ℓ ψ) f) ≅ 𝟙_ _) := by
  obtain ⟨U, hU⟩ := exists_cover_condensedArtinSchreierSheafOf_iso_regular X ψ f
  exact nonempty_upperStar_iso_unit_of_cover_regular U hU s

end ArtinSchreier

section FibreKernel

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "𝐐" => Profinite.padicAlgClRingObj ℓ

/-- The fibre kernel `Lψ(a x)` is the Artin–Schreier sheaf of `a x` on `A = (fourierLine k).left`
placed in degree `0`. -/
theorem nonempty_fourierFibreKernel_obj_iso_fourierLine (ψ : AddChar k (PadicAlgCl ℓ)) (a : k) :
    Nonempty ((fourierFibreKernel k ℓ ψ a).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (condensedArtinSchreierSheafOf 𝐐 k (fourierLine k).left
          (condensedFourierCharacter k ℓ ψ) (linearFunction k a))) :=
  nonempty_fourierFibreKernel_obj_iso k ℓ ψ a

/-- The cohomology sheaf in degree `0` of the fibre kernel `Lψ(a x)` is the `ℓ`-adic sheaf of
the Artin–Schreier sheaf of `a x`. -/
theorem nonempty_curveCohomologySheaf_fourierFibreKernel_zero_iso
    (ψ : AddChar k (PadicAlgCl ℓ)) (a : k) :
    Nonempty (curveCohomologySheaf ℓ (fourierLine k).left (fourierFibreKernel k ℓ ψ a) 0 ≅
      (adicSheafEquivCondensedMod ℓ (fourierLine k).left).inverse.obj
        (condensedArtinSchreierSheafOf 𝐐 k (fourierLine k).left
          (condensedFourierCharacter k ℓ ψ) (linearFunction k a))) := by
  obtain ⟨e⟩ := nonempty_fourierFibreKernel_obj_iso_fourierLine (k := k) (ℓ := ℓ) ψ a
  exact ⟨(adicSheafEquivCondensedMod ℓ _).inverse.mapIso
    ((DerivedCategory.homologyFunctor _ 0).mapIso e ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _)⟩

end FibreKernel

end Langlands.Henniart.Laumon
