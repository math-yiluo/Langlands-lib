import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CanonicalExtension
import Langlands.CategoryTheory.Galois.FiberFunctorIsoProof

/-!
# Monodromy of lisse sheaves on `𝔾_m` at the ends

The stalk at `gmEndPoint k e` of a lisse sheaf on `𝔾_m` is the stalk of its pullback to the
punctured end trait, with `gmLocalMonodromy` acting as the field monodromy. Paths between
geometric points conjugate cover kernels and monodromies; a lisse sheaf on whose stalk at
`gmEndPoint k e` the kernel of the covers tame at `e.opposite` acts trivially is tame at
`e.opposite`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Langlands.Henniart.LocalNumerical

section Local

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "E" => PadicAlgCl ℓ

/-- The identification of the stalk of a lisse sheaf on `𝔾_m` at `gmEndPoint k e` with the stalk
of its pullback to the punctured end trait. -/
def gmEndStalkEquiv (e : FourierEnd) (F : ProEtale.LisseSheaf ℓ (gmOpen k)) :
    ProEtale.LisseMonodromy.StalkSpace (gmEndPoint k e) F ≃ₗ[E]
      ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint (endField k) (endGenericClosure k))
        (F.upperStar ℓ (puncturedEndToGm k e)) :=
  ProEtale.LisseMonodromy.upperStarStalkLinearEquiv (puncturedEndToGm k e)
    (fieldGeometricPoint (endField k) (endGenericClosure k)) F

/-- **Local monodromy.** The identification of stalks `gmEndStalkEquiv` carries the action of
`gmLocalMonodromy k e σ` on the stalk at `gmEndPoint k e` to the field monodromy of `σ` on the
stalk of the pullback to the punctured end trait. -/
theorem gmEndStalkEquiv_gmLocalMonodromy (e : FourierEnd) (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (σ : Gal(endGenericClosure k/endField k))
    (v : ProEtale.LisseMonodromy.StalkSpace (gmEndPoint k e) F) :
    gmEndStalkEquiv k ℓ e F (gmMonodromy k ℓ e F (gmLocalMonodromy k e σ) v) =
      fieldMonodromy ℓ (endField k) (endGenericClosure k) (F.upperStar ℓ (puncturedEndToGm k e)) σ
        (gmEndStalkEquiv k ℓ e F v) :=
  (ProEtale.isCompatible_universalLisseMonodromy ℓ (endGenericClosure k)
    (puncturedEndToGm k e)).rep_apply (fieldGaloisToAut (endField k) (endGenericClosure k) σ) F v

/-- The inverse of `gmEndStalkEquiv` carries the field monodromy of `σ` to the action of
`gmLocalMonodromy k e σ`. -/
theorem gmEndStalkEquiv_symm_fieldMonodromy (e : FourierEnd) (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (σ : Gal(endGenericClosure k/endField k))
    (w : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint (endField k) (endGenericClosure k))
      (F.upperStar ℓ (puncturedEndToGm k e))) :
    (gmEndStalkEquiv k ℓ e F).symm
        (fieldMonodromy ℓ (endField k) (endGenericClosure k)
          (F.upperStar ℓ (puncturedEndToGm k e)) σ w) =
      gmMonodromy k ℓ e F (gmLocalMonodromy k e σ) ((gmEndStalkEquiv k ℓ e F).symm w) := by
  rw [LinearEquiv.symm_apply_eq, gmEndStalkEquiv_gmLocalMonodromy, LinearEquiv.apply_symm_apply]

/-- The pointwise form of `localMonodromyEquivOfStalkEquiv`. -/
theorem localMonodromyEquivOfStalkEquiv_aux (e : FourierEnd) (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    {V : FiniteRepresentation.{0, u, u + 1} E Gal(endGenericClosure k/endField k)}
    (r : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e)) →* Gal(endGenericClosure k/endField k))
    (hr : ∀ σ, r (gmLocalMonodromy k e σ) = σ)
    (θ : ProEtale.LisseMonodromy.StalkSpace (gmEndPoint k e) F ≃ₗ[E] V)
    (hθ : ∀ g v, θ (gmMonodromy k ℓ e F g v) = V.representation (r g) (θ v))
    (σ : Gal(endGenericClosure k/endField k))
    (w : ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint (endField k) (endGenericClosure k))
      (F.upperStar ℓ (puncturedEndToGm k e))) :
    θ ((gmEndStalkEquiv k ℓ e F).symm
        (fieldMonodromy ℓ (endField k) (endGenericClosure k)
          (F.upperStar ℓ (puncturedEndToGm k e)) σ w)) =
      V.representation σ (θ ((gmEndStalkEquiv k ℓ e F).symm w)) :=
  (congrArg θ (gmEndStalkEquiv_symm_fieldMonodromy k ℓ e F σ w)).trans
    ((hθ _ _).trans (congrArg (fun τ => V.representation τ (θ ((gmEndStalkEquiv k ℓ e F).symm w)))
      (hr σ)))

/-- A stalk identification `θ` carrying the monodromy of `π₁(𝔾_m)` to `V ∘ r`, for a retraction
`r` of the local monodromy map, identifies the local monodromy at `e` with `V`. -/
def localMonodromyEquivOfStalkEquiv (e : FourierEnd) (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    {V : FiniteRepresentation.{0, u, u + 1} E Gal(endGenericClosure k/endField k)}
    (r : Aut (Scheme.FiniteEtale.fiber (gmEndPoint k e)) →* Gal(endGenericClosure k/endField k))
    (hr : ∀ σ, r (gmLocalMonodromy k e σ) = σ)
    (θ : ProEtale.LisseMonodromy.StalkSpace (gmEndPoint k e) F ≃ₗ[E] V)
    (hθ : ∀ g v, θ (gmMonodromy k ℓ e F g v) = V.representation (r g) (θ v)) :
    (fieldMonodromy ℓ (endField k) (endGenericClosure k)
        (F.upperStar ℓ (puncturedEndToGm k e))).Equiv V.representation :=
  Representation.Equiv.mk ((gmEndStalkEquiv k ℓ e F).symm.trans θ) fun σ => LinearMap.ext fun w =>
    localMonodromyEquivOfStalkEquiv_aux k ℓ e F r hr θ hθ σ w

/-- Conversely, an identification of the local monodromy at `e` with `V` gives a stalk
identification carrying the action of `gmLocalMonodromy k e σ` to `V σ`. -/
theorem stalkEquiv_of_localMonodromyEquiv (e : FourierEnd) (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    {V : FiniteRepresentation.{0, u, u + 1} E Gal(endGenericClosure k/endField k)}
    (ψ : (fieldMonodromy ℓ (endField k) (endGenericClosure k)
        (F.upperStar ℓ (puncturedEndToGm k e))).Equiv V.representation) :
    ∃ θ : ProEtale.LisseMonodromy.StalkSpace (gmEndPoint k e) F ≃ₗ[E] V,
      ∀ σ v, θ (gmMonodromy k ℓ e F (gmLocalMonodromy k e σ) v) = V.representation σ (θ v) :=
  ⟨(gmEndStalkEquiv k ℓ e F).trans ψ.toLinearEquiv, fun σ v =>
    (congrArg ψ.toLinearEquiv (gmEndStalkEquiv_gmLocalMonodromy k ℓ e F σ v)).trans
      (LinearMap.congr_fun (ψ.isIntertwining' σ) _)⟩

end Local

section Paths

variable {Y : Scheme.{u}}

/-- Conjugation by a path `γ` from `t'` to `t` carries the cover kernel at `t'` of a property of
covers into the cover kernel at `t`. -/
theorem autMulEquivOfIso_mem_coverKernel {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {t t' : Spec (.of Ω) ⟶ Y}
    (γ : Scheme.FiniteEtale.fiber t' ≅ Scheme.FiniteEtale.fiber t)
    {P : ObjectProperty Y.FiniteEtale} {g : Aut (Scheme.FiniteEtale.fiber t')}
    (hg : g ∈ coverKernel t' P) : Aut.autMulEquivOfIso γ g ∈ coverKernel t P := by
  intro E hE x
  have h : g.asIso.hom.app E (γ.inv.app E x) = γ.inv.app E x := hg E hE (γ.inv.app E x)
  rw [PreGaloisCategory.mulAction_def]
  change γ.hom.app E (g.asIso.hom.app E (γ.inv.app E x)) = x
  rw [h]
  exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) (γ.inv_hom_id_app E)) x

variable (ℓ : ℕ) [Fact ℓ.Prime] {Ω : Type u} [Field Ω] (M : ProEtale.LisseMonodromy ℓ Y Ω)

/-- Transport along `γ` followed by transport back along `γ.symm` is the identity. -/
theorem monoLinear_symm_monoLinear {t t' : Spec (.of (AlgebraicClosure Ω)) ⟶ Y}
    (γ : Scheme.FiniteEtale.fiber t' ≅ Scheme.FiniteEtale.fiber t) (G : ProEtale.LisseSheaf ℓ Y)
    (v : ProEtale.LisseMonodromy.StalkSpace t' G) :
    M.monoLinear γ.symm G (M.monoLinear γ G v) = v :=
  (M.monoLinear_trans γ γ.symm G v).symm.trans
    ((congrArg (fun τ => M.monoLinear τ G v) γ.self_symm_id).trans (M.monoLinear_refl _ G v))

/-- The monodromy of the conjugate of `g` by a path `γ` is the conjugate by the transport along
`γ` of the monodromy of `g`. -/
theorem rep_autMulEquivOfIso {t t' : Spec (.of (AlgebraicClosure Ω)) ⟶ Y}
    (γ : Scheme.FiniteEtale.fiber t' ≅ Scheme.FiniteEtale.fiber t) (G : ProEtale.LisseSheaf ℓ Y)
    (g : Aut (Scheme.FiniteEtale.fiber t')) (v : ProEtale.LisseMonodromy.StalkSpace t' G) :
    M.rep t G (Aut.autMulEquivOfIso γ g) (M.monoLinear γ G v) =
      M.monoLinear γ G (M.rep t' G g v) :=
  calc M.rep t G (Aut.autMulEquivOfIso γ g) (M.monoLinear γ G v)
      = M.monoLinear (γ.symm ≪≫ g.asIso ≪≫ γ) G (M.monoLinear γ G v) := rfl
    _ = M.monoLinear (g.asIso ≪≫ γ) G (M.monoLinear γ.symm G (M.monoLinear γ G v)) :=
      M.monoLinear_trans γ.symm (g.asIso ≪≫ γ) G _
    _ = M.monoLinear γ G (M.monoLinear g.asIso G
          (M.monoLinear γ.symm G (M.monoLinear γ G v))) :=
      M.monoLinear_trans g.asIso γ G _
    _ = M.monoLinear γ G (M.rep t' G g v) :=
      congrArg (fun w => M.monoLinear γ G (M.monoLinear g.asIso G w))
        (monoLinear_symm_monoLinear ℓ M γ G v)

/-- If an automorphism `g'` at `t` conjugate to `g` acts trivially on the stalk at `t`, then `g`
acts trivially on the stalk at `t'`. -/
theorem rep_eq_self_of_autMulEquivOfIso {t t' : Spec (.of (AlgebraicClosure Ω)) ⟶ Y}
    (γ : Scheme.FiniteEtale.fiber t' ≅ Scheme.FiniteEtale.fiber t) (G : ProEtale.LisseSheaf ℓ Y)
    (g : Aut (Scheme.FiniteEtale.fiber t'))
    (h : ∀ v, M.rep t G (Aut.autMulEquivOfIso γ g) v = v)
    (v : ProEtale.LisseMonodromy.StalkSpace t' G) : M.rep t' G g v = v :=
  calc M.rep t' G g v
      = M.monoLinear γ.symm G (M.monoLinear γ G (M.rep t' G g v)) :=
        (monoLinear_symm_monoLinear ℓ M γ G _).symm
    _ = M.monoLinear γ.symm G (M.monoLinear γ G v) :=
        congrArg (M.monoLinear γ.symm G)
          ((rep_autMulEquivOfIso ℓ M γ G g v).symm.trans (h _))
    _ = v := monoLinear_symm_monoLinear ℓ M γ G v

end Paths

section Tame

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Tameness at the opposite end.** A lisse sheaf on `𝔾_m` on whose stalk at `gmEndPoint k e`
the kernel of the quotient classifying the covers tame at `e.opposite` acts trivially is tame at
`e.opposite`. The local monodromy at `e.opposite` of a wild inertia element lies in the cover
kernel at `gmEndPoint k e.opposite`; a path between the two geometric points of the connected
`𝔾_m` (`Langlands.CategoryTheory.Galois.fiberFunctorIsoExists`) conjugates it into the cover kernel
at `gmEndPoint k e`. -/
theorem isTameLisseAt_opposite_of_coverKernel (e : FourierEnd)
    (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (H : ∀ g ∈ coverKernel (gmEndPoint k e) (IsTameCoverAt k e.opposite), ∀ v,
      gmMonodromy k ℓ e F g v = v) :
    IsTameLisseAt k ℓ e.opposite F := by
  intro σ hσ w
  obtain ⟨γ⟩ := Langlands.CategoryTheory.Galois.fiberFunctorIsoExists
    (Scheme.FiniteEtale.fiber (gmEndPoint k e.opposite))
    (Scheme.FiniteEtale.fiber (gmEndPoint k e))
  have hg : gmLocalMonodromy k e.opposite σ ∈
      coverKernel (gmEndPoint k e.opposite) (IsTameCoverAt k e.opposite) :=
    fun E hE x => hE σ hσ x
  have hv : gmMonodromy k ℓ e.opposite F (gmLocalMonodromy k e.opposite σ)
      ((gmEndStalkEquiv k ℓ e.opposite F).symm w) = (gmEndStalkEquiv k ℓ e.opposite F).symm w :=
    rep_eq_self_of_autMulEquivOfIso ℓ _ γ F _
      (H _ (autMulEquivOfIso_mem_coverKernel γ hg)) _
  exact ((LinearEquiv.symm_apply_eq _).mp
    ((gmEndStalkEquiv_symm_fieldMonodromy k ℓ e.opposite F σ w).trans hv)).trans
    (LinearEquiv.apply_symm_apply _ w)

end Tame

end Langlands.Henniart.Laumon
