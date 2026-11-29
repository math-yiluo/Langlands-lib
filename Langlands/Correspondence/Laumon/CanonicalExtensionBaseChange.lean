import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CanonicalExtensionProperties
import Langlands.Correspondence.Laumon.EndBaseChange
import Langlands.Correspondence.Laumon.FieldMonodromyBaseChange

/-!
# The canonical extension and finite extensions of the ground field

The field monodromy of a pullback along a map of fields is the restriction of the field
monodromy, and the local monodromy over `k₁` of the pullback of a lisse sheaf along
`gmBaseChange k k₁` is the restriction along `res` of its local monodromy over `k`. If the
pullback of the canonical extension is special, it is the canonical extension over `k₁` of the
restriction of `V`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Langlands.Henniart.LocalNumerical

section Restrict

variable (ℓ : ℕ) [Fact ℓ.Prime] {K L Ω ΩL : Type u} [Field K] [Field L] [Field Ω] [Field ΩL]
  [Algebra K Ω] [IsSepClosure K Ω] [Algebra L ΩL] [IsSepClosure L ΩL]

/-- **Field monodromy and change of field.** Let `j : K → L` be a map of fields, `ι : Ω → Ω_L`
an extension of `j` to separable closures and `res : Gal(Ω_L/L) → Gal(Ω/K)` a homomorphism with
`ι ∘ res τ = τ ∘ ι`. For a lisse sheaf `G` on `Spec K`, the field monodromy of the pullback of
`G` to `Spec L` is the restriction along `res` of the field monodromy of `G`
(`fieldMonodromyBaseChange_commutes`). -/
def fieldMonodromyEquivRestrict (j : K →+* L) (ι : Ω →+* ΩL)
    (hι : ∀ a, ι (algebraMap K Ω a) = algebraMap L ΩL (j a)) (res : Gal(ΩL/L) →* Gal(Ω/K))
    (hres : ∀ τ a, ι (res τ a) = τ (ι a)) (G : ProEtale.LisseSheaf ℓ (Spec (.of K))) :
    FiniteRepresentation.Equiv (FiniteRepresentation.restrict res
        (fieldMonodromyRepresentation ℓ K Ω G))
      (fieldMonodromyRepresentation ℓ L ΩL (G.upperStar ℓ (Spec.map (CommRingCat.ofHom j)))) :=
  letI : Algebra K L := j.toAlgebra
  letI : Algebra K ΩL := ((algebraMap L ΩL).comp j).toAlgebra
  haveI : IsScalarTower K L ΩL := IsScalarTower.of_algebraMap_eq' rfl
  let ιK : Ω →ₐ[K] ΩL := { ι with commutes' := hι }
  Representation.Equiv.mk (fieldMonodromyBaseChange ιK G) fun τ => LinearMap.ext fun v =>
    fieldMonodromyBaseChange_commutes ιK G (res τ) τ (hres τ) v

end Restrict

/-- The restriction along a homomorphism of an equivalence of representations. -/
def _root_.Langlands.FiniteRepresentation.Equiv.restrict {K G H : Type*} [Field K] [Monoid G] [Monoid H]
    (φ : H →* G) {A B : FiniteRepresentation K G} (ψ : FiniteRepresentation.Equiv A B) :
    FiniteRepresentation.Equiv (FiniteRepresentation.restrict φ A)
      (FiniteRepresentation.restrict φ B) :=
  Representation.Equiv.mk ψ.toLinearEquiv fun h => ψ.isIntertwining' (φ h)

section BaseChange

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The local monodromy at `e` over `k₁` of the pullback of a lisse sheaf `F` on `𝔾_{m,k}` along
`gmBaseChange k k₁` is the restriction along `res` of the local monodromy of `F` at `e`, for
compatible base-change data. -/
def fieldMonodromyEquivGmBaseChange (e : FourierEnd) {j : endField k →+* endField k₁}
    {ι : endGenericClosure k →+* endGenericClosure k₁}
    {res : Gal(endGenericClosure k₁/endField k₁) →* Gal(endGenericClosure k/endField k)}
    (hb : IsEndGaloisBaseChange k k₁ j ι res) (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ (endField k₁) (endGenericClosure k₁)
        ((F.upperStar ℓ (gmBaseChange k k₁)).upperStar ℓ (puncturedEndToGm k₁ e)))
      (FiniteRepresentation.restrict res
        (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k)
          (F.upperStar ℓ (puncturedEndToGm k e)))) :=
  (FiniteRepresentation.equivOfIso
    ((fieldMonodromyFunctor ℓ (endField k₁) (endGenericClosure k₁)).mapIso
      (lisseUpperStarCompIso ℓ (puncturedEndToGm k₁ e) (gmBaseChange k k₁)
          (puncturedEndToGm_comp_gmBaseChange_of_coefficients e hb.1) F ≪≫
        (lisseUpperStarCompIso ℓ (Spec.map (CommRingCat.ofHom j)) (puncturedEndToGm k e) rfl
          F).symm))).trans
    (fieldMonodromyEquivRestrict ℓ j ι hb.2.1 res hb.2.2.1
      (F.upperStar ℓ (puncturedEndToGm k e))).symm

end BaseChange

section Iso

variable {k k₁ : Type u} [Field k] [Field k₁] [Algebra k k₁] {ℓ : ℕ} [Fact ℓ.Prime]
  {e : FourierEnd}
  {r : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e)) →* Gal(endGenericClosure k/endField k)}
  (hr : Continuous r)
  {r₁ : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k₁ e)) →*
    Gal(endGenericClosure k₁/endField k₁)}
  (hr₁ : Continuous r₁)

/-- **Base change.** For compatible base-change data `j`, `ι`, `res`, the restriction of `V` along
`res` is continuous. If `r` and `r₁` retract the local monodromy maps, the kernel of `r₁` is
contained in the special cover kernel over `k₁`, and the pullback of the canonical extension of
`V` along `gmBaseChange k k₁` is special over `k₁`, this pullback is isomorphic to the canonical
extension over `k₁` of the restriction of `V`: both are special with local monodromy the
restriction of `V` (`nonempty_iso_canonicalExtension`). -/
theorem canonicalExtension_upperStar_gmBaseChange (hloc : ∀ σ, r (gmLocalMonodromy k e σ) = σ)
    (hloc₁ : ∀ σ, r₁ (gmLocalMonodromy k₁ e σ) = σ)
    (hker₁ : r₁.ker ≤ coverKernel (gmEndPoint k₁ e) (specialCover k₁ e))
    {j : endField k →+* endField k₁} {ι : endGenericClosure k →+* endGenericClosure k₁}
    {res : Gal(endGenericClosure k₁/endField k₁) →* Gal(endGenericClosure k/endField k)}
    (hb : IsEndGaloisBaseChange k k₁ j ι res)
    (V : FiniteRepresentation.{0, u, u + 1} (PadicAlgCl ℓ) Gal(endGenericClosure k/endField k))
    (hV : IsLadicContinuous ℓ V)
    (hspecial : ∀ g ∈ coverKernel (gmEndPoint k₁ e) (specialCover k₁ e), ∀ v,
      gmMonodromy k₁ ℓ e ((canonicalExtension k ℓ e r hr V hV).upperStar ℓ (gmBaseChange k k₁))
        g v = v) :
    ∃ hV₁ : IsLadicContinuous ℓ (FiniteRepresentation.restrict res V),
      Nonempty ((canonicalExtension k ℓ e r hr V hV).upperStar ℓ (gmBaseChange k k₁) ≅
        canonicalExtension k₁ ℓ e r₁ hr₁ (FiniteRepresentation.restrict res V) hV₁) := by
  have hV₁ : IsLadicContinuous ℓ (FiniteRepresentation.restrict res V) := by
    let _ : TopologicalSpace (Module.End (PadicAlgCl ℓ) V) :=
      moduleTopology (PadicAlgCl ℓ) (Module.End (PadicAlgCl ℓ) V)
    exact (hV : Continuous V.representation).comp hb.2.2.2
  refine ⟨hV₁, ?_⟩
  obtain ⟨ψ⟩ := canonicalExtension_localMonodromy k ℓ e r hr hloc V hV
  exact nonempty_iso_canonicalExtension k₁ ℓ e r₁ hr₁ hloc₁ hker₁ _ hV₁ _ hspecial
    ⟨(fieldMonodromyEquivGmBaseChange k k₁ ℓ e hb _).trans (FiniteRepresentation.Equiv.restrict res ψ)⟩

end Iso

end Langlands.Henniart.Laumon
