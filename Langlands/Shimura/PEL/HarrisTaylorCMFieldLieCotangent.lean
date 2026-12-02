import Langlands.Algebra.RosatiSymmetricQuotient
import Langlands.Shimura.PEL.HarrisTaylorCMPolarizedClasses
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The Rosati-symmetric cotangent space of a normalized Harris Lie action -/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.AbelianScheme Langlands.Scheme.Modules

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

section LieSections

variable (κ : Type) [Field κ]

/-- The actual global Lie sections of an abelian scheme over a field. -/
def FieldLie (B : AbelianScheme (Spec (.of κ))) : Type := Γ(B.Lie, ⊤)

instance (B : AbelianScheme (Spec (.of κ))) : AddCommGroup (FieldLie κ B) :=
  inferInstanceAs (AddCommGroup Γ(B.Lie, ⊤))

instance (B : AbelianScheme (Spec (.of κ))) : Module κ (FieldLie κ B) :=
  Module.compHom Γ(B.Lie, ⊤) (Scheme.ΓSpecIso (.of κ)).inv.hom

private abbrev topChart : Over (⊤ : (Spec (.of κ)).Opens) := Over.mk (𝟙 _)

/-- The top open admits a finite Lie chart over the spectrum of a field. -/
theorem exists_fieldLieChart (B : AbelianScheme (Spec (.of κ))) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty
      (SheafOfModules.free (R := (Spec (.of κ)).ringCatSheaf.over ⊤) ι ≅ B.Lie.over ⊤) := by
  let Q := lieFiniteLocalBasisData B
  let x := IsLocalRing.closedPoint κ
  have hcov : (⨆ i, Q.X i) = ⊤ := (_root_.Opens.coversTop_iff _ _).mp Q.coversTop
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov ▸ (show x ∈ (⊤ : (Spec (.of κ)).Opens) from trivial))
  have htop : Q.X i = ⊤ := by
    apply top_unique
    intro y _
    exact (IsLocalRing.specializes_closedPoint y).mem_open (Q.X i).isOpen hi
  exact ⟨(Q.generators i).I, lieFiniteLocalBasisIndex_fintype B i,
    htop ▸ ⟨lieFiniteLocalBasisTrivialization B i⟩⟩

/-- The residue field acts through the affine global-sections isomorphism, so a
finite Lie chart gives a finite-dimensional vector space over that field. -/
instance (B : AbelianScheme (Spec (.of κ))) : Module.Finite κ (FieldLie κ B) := by
  obtain ⟨ι, _, ⟨e⟩⟩ := exists_fieldLieChart κ B
  let : Module κ Γ(B.Lie, ⊤) := inferInstanceAs (Module κ (FieldLie κ B))
  let b : Module.Basis ι Γ(Spec (.of κ), ⊤) Γ(B.Lie, ⊤) := localSectionBasis e (topChart κ)
  let σ : Γ(Spec (.of κ), ⊤) ≃+* κ := RingEquiv.ofBijective
    (Scheme.ΓSpecIso (.of κ)).hom.hom (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of κ)).hom)
  have h (c : Γ(Spec (.of κ), ⊤)) : (Scheme.ΓSpecIso (.of κ)).inv.hom (σ c) = c :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of κ)).hom_inv_id c
  change Module.Finite κ Γ(B.Lie, ⊤)
  exact Module.Finite.of_basis (b.mapCoeffs σ (fun c v => by
    change (Scheme.ΓSpecIso (.of κ)).inv.hom (σ c) • v = c • v
    rw [h]))

variable {κ} {F A : Type} [Field F] [Algebra ℚ F] [Ring A]

/-- The actual differential of a rational action on Lie sections over a field. -/
def fieldLieAction (β : Spec (.of κ) ⟶ Spec (.of F))
    (B : AbelianScheme (Spec (.of κ))) (i : A →+* End0 B) : A →+* Module.End κ (FieldLie κ B) where
  toFun a :=
    { toFun := lieRationalSectionOrderAction β B i (topChart κ) a
      map_add' := map_add _
      map_smul' c v := by
        let f : Module.End Γ(Spec (.of κ), ⊤) Γ(B.Lie, ⊤) :=
          lieRationalSectionOrderAction β B i (topChart κ) a
        let v' : Γ(B.Lie, ⊤) := v
        change f ((Scheme.ΓSpecIso (.of κ)).inv.hom c • v') =
          (Scheme.ΓSpecIso (.of κ)).inv.hom c • f v'
        exact map_smul f _ v' }
  map_zero' := by
    apply LinearMap.ext
    intro v
    exact LinearMap.congr_fun (map_zero (lieRationalSectionOrderAction β B i (topChart κ))) v
  map_one' := by
    apply LinearMap.ext
    intro v
    exact LinearMap.congr_fun (map_one (lieRationalSectionOrderAction β B i (topChart κ))) v
  map_add' a b := by
    apply LinearMap.ext
    intro v
    exact LinearMap.congr_fun (map_add (lieRationalSectionOrderAction β B i (topChart κ)) a b) v
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    exact LinearMap.congr_fun (map_mul (lieRationalSectionOrderAction β B i (topChart κ)) a b) v

end LieSections

open NumberField _root_.Algebra Langlands.Algebra.RosatiSymmetric HarrisPolarizedWeilLevel

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

variable {κ : Type} [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))
  (B : AbelianScheme (Spec (.of κ))) (i : A →ₐ[ℚ] End0 B)

/-- Pullback of Lie covectors by the actual rational endomorphism. -/
def cmLieCovectorAction (a : A) : Module.End κ (Module.Dual κ (FieldLie κ B)) :=
  (fieldLieAction β B i.toRingHom a).dualMap

/-- Lan's cotangent quotient after the polarization identifies its two Lie factors. -/
abbrev cmFieldLieCotangent : Type :=
  letI := auxiliaryStarRing D C
  Cotangent (cmLieCovectorAction β B i)

/-- The rank calculation for the actual normalized Lie representation at a field point. -/
def CMFieldLieCotangentRankStatement : Prop :=
  ∀ (κ : Type) [Field κ] (β : Spec (.of κ) ⟶ Spec (.of F))
    (B : AbelianScheme (Spec (.of κ))) (i : A →ₐ[ℚ] End0 B),
    D.HarrisTaylorCMDeterminantDimensionCondition C β B i →
    Module.finrank κ (cmFieldLieCotangent D C β B i) = n - 1

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
