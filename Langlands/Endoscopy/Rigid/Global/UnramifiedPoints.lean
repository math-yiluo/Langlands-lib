import Langlands.Endoscopy.Rigid.Global.SchemeLocalization
import Langlands.Global.IntegralModelCompletions
import Langlands.Global.FiniteCompletionLocalField
import Langlands.GroupScheme.LocalUnramifiedIntegralCocycle
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Integral points over the maximal unramified extension

For a fixed model over the S-integers we use its completion away from S and
the integral elements in the fixed field of the kernel of reduction.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Fixed

variable (R K L : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  (D : Subgroup Gal(L/K))

/-- Integral elements of the fixed field, viewed inside the chosen closure. -/
def fixedIntegers : Subalgebra R L :=
  integralClosure R L ⊓
    (IntermediateField.fixedField D).toSubalgebra.restrictScalars R

omit [IsFractionRing R K] [IsDomain R] in
theorem mem_fixedIntegers (x : L) :
    x ∈ fixedIntegers R K L D ↔ IsIntegral R x ∧ ∀ σ ∈ D, σ x = x :=
  and_congr_right fun _ => IntermediateField.mem_fixedField_iff D x

variable {R K L} {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)

/-- Image of integral points via the given generic-fiber isomorphism. -/
def fixedIntegralPoints : Subgroup (G.affinePoints (CommAlgCat.of K L)) :=
  (M.subalgebraPointMap L (fixedIntegers R K L D)).range.comap
    (M.modelPointEquiv L).toMonoidHom

theorem fixedIntegralPoints_fixed (σ : Gal(L/K)) (hσ : σ ∈ D)
    {x : G.affinePoints (CommAlgCat.of K L)}
    (hx : x ∈ fixedIntegralPoints D M) : G.affinePointMap (CommAlgCat.ofHom σ.toAlgHom) x = x := by
  let T := fixedIntegers R K L D
  let j := CommAlgCat.ofHom T.val
  let f := CommAlgCat.ofHom (σ.toAlgHom.restrictScalars R)
  have he : j ≫ f = j := by
    ext a
    exact (mem_fixedIntegers R K L D a.val).mp a.property |>.2 σ hσ
  obtain ⟨a, ha⟩ := hx
  change M.group.affinePointMap j a = M.modelPointEquiv L x at ha
  apply (M.modelPointEquiv L).injective
  rw [M.modelPointEquiv_affinePointMap, ← ha]
  exact DFunLike.congr_fun ((M.group.affinePointMap_comp j f).symm.trans
    (congrArg M.group.affinePointMap he)) a

end Fixed

open NumberField IsDedekindDomain GroupScheme.GaloisPointComparison

variable {F : Type u} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

local notation "K" => w.adicCompletion F
local notation "Ω" => AlgebraicClosure (w.adicCompletion F)

local instance finiteValuativeRel : ValuativeRel K := Langlands.Global.FiniteCompletion.valuativeRel w
local instance finiteLocalField : IsNonarchimedeanLocalField K :=
  Langlands.Global.FiniteCompletion.isNonarchimedeanLocalField w

/-- Inertia in the actual local Galois group, the kernel of residue-field action. -/
def placeInertia : Subgroup Gal(Ω/K) := LocalGalois.SepClosed.absoluteInertia K Ω

instance placeInertia_normal : (placeInertia w).Normal := by
  unfold placeInertia
  infer_instance

variable {G : GroupScheme (Spec (CommRingCat.of F))} {S : Finset (HeightOneSpectrum (𝓞 F))}
  (M : IntegralModel ((S : Set (HeightOneSpectrum (𝓞 F))).integer F) F G)

local instance integerAlgebra : Algebra (w.adicCompletionIntegers F) Ω :=
  ((algebraMap K Ω).comp (algebraMap (w.adicCompletionIntegers F) (w.adicCompletion F))).toAlgebra

local instance integerSMul : SMul (w.adicCompletionIntegers F) Ω := (integerAlgebra w).toSMul

local instance fieldSMul : SMul K Ω := (inferInstance : Algebra K Ω).toSMul

local instance integerTower : IsScalarTower (w.adicCompletionIntegers F) K Ω :=
  IsScalarTower.of_algebraMap_eq (R := w.adicCompletionIntegers F) (S := K) (A := Ω) fun _ => rfl

/-- The subgroup `G(O_{Fᵘ_v})` defined by the fixed global integral model. -/
def unramifiedPoints (hw : w ∉ S) :
    Subgroup ((baseChanged F K G).affinePoints (CommAlgCat.of K Ω)) :=
  fixedIntegralPoints (placeInertia w)
    (Langlands.Global.IntegralModelCompletions.model F S ⟨w, hw⟩ M)

theorem unramifiedPoints_fixed (hw : w ∉ S) (σ : Gal(Ω/K)) (hσ : σ ∈ placeInertia w)
    {x : (baseChanged F K G).affinePoints (CommAlgCat.of K Ω)}
    (hx : x ∈ unramifiedPoints w M hw) : σ • x = x :=
  fixedIntegralPoints_fixed (placeInertia w)
    (Langlands.Global.IntegralModelCompletions.model F S ⟨w, hw⟩ M) σ hσ hx

end Langlands.Endoscopy.Rigid.Global
