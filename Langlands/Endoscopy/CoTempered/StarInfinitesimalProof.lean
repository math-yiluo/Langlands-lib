import Langlands.Endoscopy.CoTempered.StarInfinitesimal
import Langlands.Endoscopy.CoTempered.StandardBlockSum
import Langlands.Endoscopy.Parameter.LocalWeilDeligne
import Langlands.Galois.QuadraticFrobeniusPatching.CharacterRigidity

/-! # Comparing the diagonal restrictions by cuspidal support -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Matrix
open scoped Classical
universe u g r i o t v k a l s

namespace StarCuspidalTrace
section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {n : ℕ}

/-- Inflate the infinitesimal parameter to a parameter with trivial Deligne action. -/
private def inflate (φ : LRep nonarchimedean (weilSubgroup F E) n) :
    LRep nonarchimedean (weilSubgroup F E) n := by
  let f := artinLambda F E φ
  refine ⟨f.comp (MonoidHom.fst _ _),wdWeil_semisimple (artinNorm F E) φ,?_,?_⟩
  · change Continuous f
    have h : Continuous (fun w => (f w).val) := wdWeil_continuous (artinNorm F E) φ
    refine Units.continuous_iff.mpr ⟨h,?_⟩
    simpa only [Function.comp_def, map_inv] using
      h.comp (continuous_inv : Continuous (Inv.inv : ↥(weilSubgroup F E) → _))
  · intro i j
    refine ⟨MvPolynomial.C ((f 1).val i j),fun _ => ?_⟩
    rw [MvPolynomial.eval_C]
    rfl

private theorem conjugate (red : CompleteReducibilityStatement.{u})
    (φ ψ : LRep nonarchimedean (weilSubgroup F E) n)
    (h : ∀ w, trace (artinLambda F E φ w).val = trace (artinLambda F E ψ w).val) :
    ∃ g : ComplexGL n, ∀ w, g * artinLambda F E φ w = artinLambda F E ψ w * g := by
  have he : (matrixObject (inflate φ).val).representation.character =
      (matrixObject (inflate ψ).val).representation.character := by
    funext z
    change LinearMap.trace ℂ _ (toLin' (artinLambda F E φ z.1).val) =
      LinearMap.trace ℂ _ (toLin' (artinLambda F E ψ z.1).val)
    rw [trace_toLin'_eq, trace_toLin'_eq, h]
  obtain ⟨f⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    ((red F E n).1 (inflate φ)) ((red F E n).1 (inflate ψ)) he
  let m : ComplexGL n := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv f.toLinearEquiv)
  refine ⟨m, fun w => ?_⟩
  apply GeneralLinearGroup.toLin.injective
  rw [map_mul, map_mul, show GeneralLinearGroup.toLin m = _ from
    GeneralLinearGroup.toLin.apply_symm_apply _]
  exact Units.ext (f.isIntertwining' (w,1))
end

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {x : Key K} {p : B.Presentation x} {N : p.Counts} {y : N.Occ}
    {X : StarData.{u,g,r,i,o}} {T : StarKeyData X B p}
    {I : InfinitesimalData.{t,v,k,s} B.C} {D : B.Duality}

private theorem move {P Q : StarPlace.{u,t} V}
    {f : ∀ b : HalfSegment Λ, LRep nonarchimedean (weilSubgroup P.F P.E) (S.size b)}
    {g : ∀ b : HalfSegment Λ, LRep nonarchimedean (weilSubgroup Q.F Q.E) (S.size b)}
    (e : P = Q) (h : HEq f g) (A : StarCuspidalTrace D Q S g) :
    Nonempty (StarCuspidalTrace D P S f) := by
  subst Q
  cases eq_of_heq h
  exact ⟨A⟩

private theorem source (Z : B.AubertRow I p.residual) (assigned : Z.Assigned D)
    (H : StarMarked R S T N y)
    (A : StarCuspidalTrace D (X.factors.place T.base) S H.ordinary.segment)
    (w : weilSubgroup X.factors.F X.factors.E) :
    A.value ⟨(B.P p.residual).group,(B.packet p.residual).label T.inducingOcc⟩ w =
      trace (artinLambda X.factors.F X.factors.E (associatedArtinRep X.factors.ψ₀) w).val := by
  let j := assigned.choose.symm T.inducingOcc
  have he := assigned.choose_spec.1 (assigned.choose.symm T.inducingOcc)
  rw [Equiv.apply_symm_apply] at he
  change (B.packet p.residual).label T.inducingOcc = D.dual _ (Z.swap.old.label j) at he
  have old : (⟨(B.P p.residual).group,Z.swap.old.label j⟩ : TableIrr B) =
      ⟨(B.P Z.swap.original).group,(B.packet Z.swap.original).label j⟩ := by
    apply Sigma.ext (B.unique ((B.group_eq p.residual).trans (B.group_eq Z.swap.original).symm))
    exact eqRec_heq _ _
  rw [he, A.dual, old]
  obtain ⟨v,rfl⟩ := T.field₀.move.surjective w
  obtain ⟨φ,hφ⟩ := Quotient.exists_rep Z.swap.φ.val
  obtain ⟨ψ,hψ,hT⟩ := T.inducingParam
  have eq : aClassOf (swapRep φ) = aClassOf ψ :=
    (congrArg swapClass hφ).trans (Z.swap.swapped.trans hψ.symm)
  let d := (artinNorm X.factors.F X.factors.E).diagonal (T.field₀.move v)
  refine (A.tempered Z.swap.original Z.swap.tempered j T.field₀.move T.field₀.agrees φ hφ v).trans ?_
  refine Eq.trans ?_ (hT v d d)
  obtain ⟨g,hg⟩ := Quotient.exact eq
  have hg' : g * φ.val ((v,d),d) = ψ.val ((v,d),d) * g := hg ((v,d),d)
  change trace (φ.val ((v,d),d)).val = trace (ψ.val ((v,d),d)).val
  rw [← trace_units_conj g, ← Units.val_mul, hg', Units.val_mul, Matrix.mul_assoc,
    Units.mul_inv, Matrix.mul_one]

private theorem standard {H H' : LocalGroup.{g}} {τ : H.Irr.{g,r}} {τ' : H'.Irr.{g,r}}
    {G : LocalGroup.{g}} {π : G.Irr.{g,r}} {m : HalfMultisegment Λ}
    (e : H = H') (h : HEq τ τ') (std : S.IsStandardModule π m τ) :
    S.IsStandardModule π m τ' := by
  subst H'
  cases eq_of_heq h
  exact std

private theorem ordinary (H : StarMarked R S T N y)
    (A : StarCuspidalTrace D (X.factors.place T.base) S H.ordinary.segment)
    (w : weilSubgroup X.factors.F X.factors.E) :
    A.value ⟨(B.P p.residual).group,(B.packet p.residual).label T.inducingOcc⟩ w =
      trace (artinLambda X.factors.F X.factors.E X.factors.φπ₀ w).val := by
  have std := standard H.ordinary.group H.ordinary.label H.hnt.standard₀
  rw [T.inducing] at std
  obtain ⟨I',_,q,hq,_⟩ := std.2.2
  have add := A.quotient (B.P p.residual).group (B.P H.ordinary.key).group
    ((B.packet p.residual).label T.inducingOcc) ((B.packet H.ordinary.key).label H.ordinary.occ)
    H.hnt.m₀ I' q hq w
  let d := (artinNorm X.factors.F X.factors.E).diagonal w
  refine add.trans ?_
  change _ = character X.factors.φπ₀ (w,d)
  rw [H.ordinary.decomposes.character_eq, Multiset.map_cons, Multiset.sum_cons]
  refine congrArg (· + _) ?_
  obtain ⟨ψ,hψ,e⟩ := H.ordinary.parameter
  obtain ⟨v,hv⟩ := H.ordinary.coord.move.surjective w
  subst w
  exact (A.tempered H.ordinary.key H.ordinary.temp H.ordinary.occ H.ordinary.coord.move
    H.ordinary.coord.agrees ψ hψ v).trans (e v d d)

end StarCuspidalTrace
set_option maxHeartbeats 800000 in
theorem starInfinitesimal : StarInfinitesimalStatement.{u,g,r,i,o,t,v,k,a,l,s} := by
  intro red V _ _ K B J R Λ S x p N y X T H I Z D assigned A dom tr
  obtain ⟨C⟩ := StarCuspidalTrace.move (P := X.factors.place T.base)
    (f := H.ordinary.segment) dom.1.1 dom.2.2 tr
  apply StarCuspidalTrace.conjugate red
  intro w
  exact (StarCuspidalTrace.source Z assigned H C w).symm.trans (StarCuspidalTrace.ordinary H C w)

end Langlands.Endoscopy.CoTempered
