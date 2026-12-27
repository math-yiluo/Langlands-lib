import Langlands.Stabilization.Geometric.Descent.SingleRational
import Langlands.Stabilization.Geometric.Descent.IndexedTransport

/-! # Rational descent over a central local semisimple class -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

section Field

open CategoryTheory.CartesianMonoidalCategory

variable {F : Type u} [Field F] {Q : GroupScheme (Spec (CommRingCat.of F))}
    {x : rationalPoints Q}

/-- A central section has the ambient group itself as full centralizer. -/
theorem CentralSection.represents (hx : CentralSection x) :
    (Q.pointCentralizer x).IsRepresentedBy (𝟙 Q) := by
  refine ⟨inferInstanceAs (Mono (𝟙 Q.X)), le_antisymm ?_ ?_⟩
  · intro T t _
    rw [mem_pointCentralizer]
    exact (hx T (toUnit T) t).eq.symm
  · intro T t _
    refine ⟨t, ?_⟩
    change t ≫ 𝟙 Q.X = t
    exact Category.comp_id t

def CentralSection.fullIso (hx : CentralSection x) (hQ : IsConnectedReductive Q) :
    Q ≅ (fullCentralizer hQ x).group :=
  hx.represents.isoOfIsRepresentedBy (fullCentralizer hQ x).represents

theorem CentralSection.connected (hx : CentralSection x) (hQ : IsConnectedReductive Q) :
    ConnectedSpace (fullCentralizer hQ x).group.X.left :=
  (Scheme.homeoOfIso ((Grp.forget (Over _) ⋙ Over.forget _).mapIso
    (hx.fullIso hQ))).connectedSpace_iff.mp hQ.connectedSpace

end Field

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q}
    {χ : q.globalKernel.Character} {c : χ.SS S}

theorem localizeClass_injective_at_central (hS : S.Nonempty) (j : Q.Index)
    (a b : RationalSS (Q.component j)) (ha : a.Central)
    (he : localizeClass Q S j a = localizeClass Q S j b) : a = b := by
  have hc : localizeClass Q S j a = ConjClasses.mk (Q.rationalAt S j b.rep) := by
    rw [he, localizeClass, ← b.mk_rep]
    rfl
  obtain ⟨g, hg⟩ := isConj_iff.mp ((localizeClass_eq_iff S j a _).mp hc)
  have hcomm : Commute (Q.rationalAt S j a.rep) g := by
    apply funext
    intro v
    exact (commute_of_mem_center
      ((central_onPoints_iff ((Q.localization v.val).component j) a.rep).mpr ha) (g v)).eq
  rw [← hcomm.eq, mul_inv_cancel_right] at hg
  exact Subtype.ext (a.mk_rep.symm.trans ((congrArg ConjClasses.mk
    (Q.rationalAt_injective hS j hg)).trans b.mk_rep))

/-- Even without an assumption on the derived group there is at most one
rational lift of a central semisimple class. -/
theorem RationalFibre.subsingleton_of_central
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hc : (quotientClass q c).Central) : Subsingleton (RationalFibre q c) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  have hne : S.Nonempty := ⟨_, hS w⟩
  constructor
  rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩
  have hij : Q.indices S i = Q.indices S j := congrArg Sigma.fst (ha.trans hb.symm)
  obtain rfl := Q.oneToOne S hS hij
  have hcentral := (central_localize_iff Q S ⟨i, a⟩).mp (ha.symm ▸ hc) hne
  have he : localizeClass Q S i a = localizeClass Q S i b :=
    eq_of_heq (Sigma.mk.inj (ha.trans hb.symm)).2
  obtain rfl := localizeClass_injective_at_central hne i a b hcentral he
  rfl

variable {T : GeometricTests χ S} {D : DistributionBasis χ S T} {e : D.Γ}
    {K : ∀ i, Levels (G.component i).G}

theorem InvariantTerm.central_image (Y : InvariantTerm.{u,v,w,r} D e)
    (hc : CentralΓ q D e) : CentralSection Y.image := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  have h := (central_localize_iff Q S Y.fibre.val).mp
    (Y.fibre.property.symm ▸ (show (quotientClass q (D.semisimple e)).Central from hc))
    ⟨_, T.arch w⟩
  exact (RationalSS.central_iff (c := Y.fibre.val.2) (x := Y.image) rfl).mp h

namespace InvariantSum

variable (Z : InvariantSum.{u,v,w,r} D e K) (hc : CentralΓ q D e)

include hc in
theorem central_inner (d : RationalFibre q (D.semisimple e)) (hd : Z.weight d ≠ 0) :
    Z.endoscopicInner d = (Z.term d hd).C.aEndEll (Z.term d hd).coordinate.val := by
  rw [endoscopicInner, dite_eq_left hd]
  let Y := Z.term d hd
  exact Y.endoscopicValue_of_connected ((Y.central_image hc).connected _)
    Y.coordinate Y.jordan

include hc in
theorem central_descent_iff (C : CoefficientFamilies.{u,v,w,r} D) :
    Z.EndoscopicDescent C ↔
      ((∀ d, Z.weight d = 0) → C.aEndEll e = 0) ∧
      ∀ d (hd : Z.weight d ≠ 0),
        C.aEndEll e = (Z.term d hd).C.aEndEll (Z.term d hd).coordinate.val := by
  let := RationalFibre.subsingleton_of_central T.arch hc
  have hf : (Function.support fun d => Z.weight d * Z.endoscopicInner d).Finite :=
    Set.toFinite _
  rw [EndoscopicDescent, and_iff_right hf]
  have hzero (h : ∀ d, Z.weight d = 0) : Z.endoscopicValue = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun d => mul_eq_zero_of_left (h d) _
  have hsingle (d : RationalFibre q (D.semisimple e)) (hd : Z.weight d ≠ 0) :
      Z.endoscopicValue = (Z.term d hd).C.aEndEll (Z.term d hd).coordinate.val := by
    have hw : Z.weight d = 1 := by
      unfold weight fibreWeight invariantWeight at hd ⊢
      split <;> simp_all
    change (∑ᶠ a, Z.weight a * Z.endoscopicInner a) = _
    rw [finsum_eq_single _ d (fun a ha => (ha (Subsingleton.elim a d)).elim),
      hw, one_mul, Z.central_inner hc d hd]
  constructor
  · intro he
    exact ⟨fun h => he.trans (hzero h), fun d hd => he.trans (hsingle d hd)⟩
  · rintro ⟨hz, hs⟩
    by_cases h : ∀ d, Z.weight d = 0
    · exact (hz h).trans (hzero h).symm
    obtain ⟨d, hd⟩ := not_forall.mp h
    exact (hs d hd).trans (hsingle d hd).symm

end InvariantSum
end Langlands.Stabilization.Geometric.Descent
