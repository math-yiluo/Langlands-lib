import Langlands.Ngo.Counting.CompletedPointDescent
import Langlands.Ngo.Counting.CompletedPointsProof
import Langlands.GroupScheme.IdentityComponentRationalGalois

/-! # Naturality and reflection of descent on completed points -/

noncomputable section
namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open Function ValuativeRel Endoscopy.TwistedConjugacy TwistedCoset GaloisPoint

universe u

private theorem transferFixed {R S : Type*} [Group R] [Group S]
    (e : R ≃* S) (s : R ≃* R) (t : S ≃* S) (h : Semiconj e s t) :
    ∃ d : rational t ≃* rational s, ∀ b, e (d b).val = b.val := by
  have hf (x : R) : e x ∈ rational t ↔ x ∈ rational s := by
    change t (e x) = e x ↔ s x = x
    rw [← h x, e.injective.eq_iff]
  let f := (e.toMonoidHom.comp (rational s).subtype).codRestrict (rational t)
    (fun x => (hf x.val).mpr x.property)
  have hi : Injective f := fun _ _ hxy => Subtype.ext (e.injective (congrArg Subtype.val hxy))
  have hs : Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨⟨x, (hf x).mp hy⟩, rfl⟩
  let d := MulEquiv.ofBijective f ⟨hi, hs⟩
  exact ⟨d.symm, fun b => congrArg Subtype.val (d.apply_symm_apply b)⟩

private theorem reflectPeriod {R S : Type*} (s : R → R) (t : S → S) (f : R → S)
    (hi : Injective f) (h : Semiconj f s t) {n : ℕ} {z : R} (hz : IsPeriodicPt t n (f z)) :
    IsPeriodicPt s n z :=
  hi ((h.iterate_right n z).trans hz)

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
private theorem uniqueMap {j j'} (hj : IsCompletedPointMap F G j)
    (hj' : IsCompletedPointMap F G j') : j = j' := by
  obtain ⟨i, hi, ha⟩ := hj
  obtain ⟨i', hi', ha'⟩ := hj'
  have eq : i' = i := AlgHom.ext fun x => (hi' x).trans (hi x).symm
  subst i'
  apply MonoidHom.ext
  intro a
  obtain ⟨p, hp, he⟩ := ha a
  obtain ⟨q, hq, he'⟩ := ha' a
  have : p = q := relativeExtend_injective F (inertiaFixedField F) (SeparableClosure F) G
    (hp.trans hq.symm)
  subst q
  exact (baseChangeCoeffEquiv F (CompletedField F) G).injective (he.symm.trans he')

set_option maxHeartbeats 2500000 in
private theorem pointAction (Fr : Gal(SeparableClosure F/F))
    (hFr : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[F]) :
    let K := SeparableClosure F
    let I := separableInertia F
    let L := CompletedField F
    let B := G.affinePoints (CommAlgCat.of F K)
    let σ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
    let s := rationalConjugate F L G σ
    ∃ j, IsCompletedPointMap F G j ∧ Injective j ∧
      (∀ a : fixedGroup I B, ∃ b, b.val = Fr • a.val ∧ j b = s (j a)) ∧
      (∀ z, (∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n z) ↔ ∃ a, j a = z) ∧
      ∃ e : fixedGroup Gal(K/F) B ≃* rational s,
        (∀ b a, b.val = a.val → (e b).val = j a) ∧
        ∀ (p : rationalPoints G) b, b.val = baseChangeCoeffEquiv F K G
          (rationalExtend F K G p) → (e b).val = rationalExtend F L G p := by
  intro K I L B σ s
  obtain ⟨_, i, hi, hpts⟩ := (completedPoints F).2 Fr hFr
  obtain ⟨ρ, J, hρ, hJ, hinj, he, hper, w, hw, hw'⟩ := hpts G
  let e := baseChangeCoeffEquiv F L G
  let j := e.symm.toMonoidHom.comp J
  let t := MulDistribMulAction.toMulEquiv (G.affinePoints (CommAlgCat.of F L)) σ
  have hj (a) : e (j a) = J a := e.apply_symm_apply _
  have hs : Semiconj e s t := fun a => baseChangeCoeffEquiv_rationalConjugate F L G σ a
  refine ⟨j, ⟨i, hi, ?_⟩, e.symm.injective.comp hinj, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨b, hb, hb'⟩ := hJ a
    exact ⟨b, hb, hb'.trans (hj a).symm⟩
  · intro a
    refine ⟨ρ a, hρ a, e.injective ?_⟩
    exact ((hj (ρ a)).trans (he a)).trans ((hs (j a)).trans (congrArg t (hj a))).symm
  · intro z
    constructor
    · rintro ⟨n, hn, hz⟩
      obtain ⟨a, ha⟩ := (hper (e z)).mp ⟨n, hn, hz.map hs⟩
      exact ⟨a, e.injective ((hj a).trans ha)⟩
    · rintro ⟨a, rfl⟩
      obtain ⟨n, hn, ha⟩ := (hper (e (j a))).mpr ⟨a, (hj a).symm⟩
      exact ⟨n, hn, reflectPeriod s t e e.injective hs ha⟩
  obtain ⟨d, hd⟩ := transferFixed e s t hs
  refine ⟨w.trans d, ?_, ?_⟩
  · intro b a h
    exact e.injective ((hd (w b)).trans ((hw b a h).trans (hj a).symm))
  · intro p b hb
    have hb' := hb.trans (baseChangeCoeffEquiv_rationalExtend F K G p)
    exact e.injective (((hd (w b)).trans (hw' _ b hb')).trans
      (baseChangeCoeffEquiv_rationalExtend F L G p).symm)

set_option maxHeartbeats 1000000 in
omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem mapsCommute {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
    (f : G ⟶ H) {j J} (hj : IsCompletedPointMap F G j) (hJ : IsCompletedPointMap F H J) :
    let i := G.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F))
    let t := rationalPoints.map ((GroupScheme.baseChange (baseMap F (CompletedField F))).map f)
    ∀ a, ∃ b, i a.val = b.val ∧ t (j a) = J b := by
  intro i t a
  have hf : i a.val ∈ fixedGroup (separableInertia F)
      (H.affinePoints (CommAlgCat.of F (SeparableClosure F))) := by
    intro g
    exact (DFunLike.congr_fun (G.affinePointsTarget_naturality f
      (CommAlgCat.ofHom g.val.toAlgHom)) a.val).trans (congrArg i (a.property g))
  let b := (⟨i a.val, hf⟩ : fixedGroup (separableInertia F)
    (H.affinePoints (CommAlgCat.of F (SeparableClosure F))))
  refine ⟨b, rfl, ?_⟩
  obtain ⟨u, hu, ha⟩ := hj
  obtain ⟨v, hv, hb⟩ := hJ
  have eq : v = u := AlgHom.ext fun x => (hv x).trans (hu x).symm
  subst v
  obtain ⟨p, hp, hp'⟩ := ha a
  obtain ⟨q, hq, hq'⟩ := hb b
  let U := inertiaFixedField F
  let L := CompletedField F
  have h : G.affinePointsTarget f (CommAlgCat.of F U) p = q := by
    apply relativeExtend_injective F U (SeparableClosure F) H
    exact (DFunLike.congr_fun (G.affinePointsTarget_naturality f
      (CommAlgCat.ofHom U.val)) p).trans ((congrArg i hp).trans hq.symm)
  subst q
  apply (baseChangeCoeffEquiv F L H).injective
  exact (baseChangeCoeffEquiv_map F L f (j a)).trans
    ((congrArg (G.affinePointsTarget f (CommAlgCat.of F L)) hp'.symm).trans
      ((DFunLike.congr_fun (G.affinePointsTarget_naturality f
        (CommAlgCat.ofHom u)) p).symm.trans hq'))

set_option maxHeartbeats 2000000 in
/-- The unique unramified embeddings are natural, and a homomorphism
injective on completed points reflects descent to the inertia field. -/
theorem completedPointDescent : CompletedPointDescentStatement.{u} := by
  intro F _ _ _ _ G _ _ K I L B
  obtain ⟨Fr, hFr⟩ := (completedPoints F).1
  obtain ⟨j, hj, hi, _, hp, _⟩ := pointAction F G Fr hFr
  refine ⟨⟨j, hj, fun j' hj' => uniqueMap F G hj' hj⟩, ?_⟩
  intro j' hj'
  obtain rfl := uniqueMap F G hj' hj
  refine ⟨hi, ?_, ?_⟩
  · intro g hg
    obtain ⟨k, hk, _, hs⟩ := pointAction F G g hg
    obtain rfl := uniqueMap F G hk hj
    exact hs
  intro H _ _ f J hJ
  unfold CompletedPointSquare
  intro i t
  have hnat := mapsCommute F G f hj hJ
  refine ⟨hnat, ?_⟩
  intro ht b z hb
  obtain ⟨k, hk, hki, _, hkp, _⟩ := pointAction F H Fr hFr
  obtain rfl := uniqueMap F H hk hJ
  let σ := completedFieldAut F (Fr.restrictNormal (inertiaFixedField F))
  have hs : Semiconj t (rationalConjugate F L G σ) (rationalConjugate F L H σ) :=
    fun x => (rationalConjugate_naturality F L f σ x).symm
  obtain ⟨n, hn, hz⟩ := (hkp (t z)).mpr ⟨b, hb⟩
  obtain ⟨a, ha⟩ := (hp z).mp ⟨n, hn, reflectPeriod _ _ t ht hs hz⟩
  obtain ⟨c, hc, hc'⟩ := hnat a
  have hcb : c = b := hki (hc'.symm.trans ((congrArg t ha).trans hb.symm))
  exact ⟨a, hc.trans (congrArg Subtype.val hcb), ha⟩

end Langlands.Ngo.Counting
