import Langlands.Endoscopy.Rigid.Global.SchemePush
import Langlands.Endoscopy.Rigid.DerivedCentreFirstMap

/-! # Conjugating a global rigid cocycle into a subgroup -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois TwistedConjugacy
open GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  {E : PExtension ιF} {Z G T : GroupScheme (Spec (CommRingCat.of F))}
  {i : Z ⟶ T} {j : Z ⟶ G} (f : T ⟶ G)

local notation "K" => AlgebraicClosure F
local notation "A" => CommAlgCat.of F (AlgebraicClosure F)
local notation "m" => T.affinePointsTarget f A

variable (z : RigidCocycle E _ (pointSubgroup (AlgebraicClosure F) j))
  (g : G.affinePoints (CommAlgCat.of F (AlgebraicClosure F)))
  (x : RigidCocycle E _ (pointSubgroup (AlgebraicClosure F) i))

/-- On the extension itself, the inclusion of the subgroup cocycle is the
specified conjugate of the original cocycle. -/
def IsConjugateLift : Prop := ∀ w : E.carrier,
  (m) (x.val.val w) = g⁻¹ * z.val.val w * E.proj w • g

/-- A conjugate that lands in a subgroup containing the given central
subgroup lifts uniquely as a rigid cocycle. -/
theorem existsUnique_conjugateLift [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (hf : Function.Injective (m)) (hs : i ≫ f = j) (hj : IsCentral j)
    (hr : ∀ w : E.carrier, g⁻¹ * z.val.val w * E.proj w • g ∈ (m).range) :
    ∃! x : RigidCocycle E _ (pointSubgroup K i), IsConjugateLift f z g x := by
  classical
  let lift := Function.invFun (m)
  let c : E.carrier → T.affinePoints A := fun w => lift (g⁻¹ * z.val.val w * w • g)
  have hc : ∀ w : E.carrier, (m) (c w) = g⁻¹ * z.val.val w * w • g := fun w =>
    Function.invFun_eq (MonoidHom.mem_range.mp (hr w))
  have hmul : ∀ v w, c (v * w) = c v * v • c w := by
    intro v w
    apply hf
    rw [map_mul, E.smul_def, affinePointsTarget_smul, ← E.smul_def, hc, hc, hc, z.val.property]
    simp only [smul_mul', smul_inv', mul_smul]
    group
  have hlc : IsLocallyConstant c :=
    (((IsLocallyConstant.const g⁻¹).mul z.property.1).mul
      ((isLocallyConstant_smul_affinePoint F K G g).comp_continuous E.proj.continuous)).comp lift
  have hband : ∀ p, c (E.incl p) ∈ pointSubgroup K i := by
    intro p
    have hp := z.property.2 p
    have hcomm := Subgroup.mem_center_iff.mp (pointSubgroup_le_center hj hp) g
    obtain ⟨y, hy⟩ := hp
    refine ⟨y, hf ?_⟩
    rw [hc, E.smul_def, E.proj_incl, one_smul, mul_assoc, ← hcomm, inv_mul_cancel_left]
    change (y ≫ i.hom.hom) ≫ f.hom.hom = _
    rw [Category.assoc, show i.hom.hom ≫ f.hom.hom = j.hom.hom from
      congrArg (fun φ => φ.hom.hom) hs]
    exact hy
  refine ⟨⟨⟨c, hmul⟩, hlc, hband⟩, hc, ?_⟩
  intro y hy
  apply Subtype.ext
  apply Subtype.ext
  exact funext fun w => hf ((hy w).trans (hc w).symm)

variable {f z g x} {v : Place F} {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}
  (hx : IsConjugateLift f z g x) (L : LocalizingMap v E W)

include hx in
/-- Localizing the global conjugate gives the corresponding local conjugate
with the image of the original conjugator. -/
theorem IsConjugateLift.atPlace (w : W.carrier) :
    (baseChanged F (Completion v) T).affinePointsTarget (atCompletion v f)
      (CommAlgCat.of (Completion v) (AlgebraicClosure (Completion v)))
      ((localizeCocycle L (schemeCoefficientMap ιF v i) x).val.val w) =
        (localizePoint ιF v G g)⁻¹ * (localizeCocycle L (schemeCoefficientMap ιF v j) z).val.val w *
          W.proj w • localizePoint ιF v G g := by
  have he := congrArg (localizePoint ιF v G) (hx (L.map w))
  rw [localizePoint_target, map_mul, map_mul, map_inv, L.proj_map, localizePoint_smul] at he
  exact he

include hx in
/-- The image of the localized class is the localization of the original class. -/
theorem IsConjugateLift.map_localization (hs : i ≫ f = j) :
    Rigid.schemeMap W (atCompletion v i) (atCompletion v j) (atCompletion v f)
      (atCompletion v (𝟙 Z)) (square_atCompletion (show i ≫ f = 𝟙 Z ≫ j from hs.trans (Category.id_comp j).symm) v)
      (schemeLocalization i L (RigidH1.mk E x)) = schemeLocalization j L (RigidH1.mk E z) := by
  symm
  exact Quotient.sound ⟨localizePoint ιF v G g, hx.atPlace L⟩

end Langlands.Endoscopy.Rigid.Global
