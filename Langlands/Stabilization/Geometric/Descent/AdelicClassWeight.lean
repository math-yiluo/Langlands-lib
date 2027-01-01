import Langlands.Stabilization.Geometric.Descent.AdelicRationalSum
import Langlands.Stabilization.Geometric.Descent.GeometricEllipticity
import Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizerProof
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatioProof

/-! # The rational indicator on an adelic class -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {c : χ.SS S}

namespace RationalSS

variable {C : Component F} {x y : C.points}

/-- An adelic transporter changes the outside conjugator without changing the levels. -/
theorem outside_of_diagonal {K : Levels C.G}
    (h : IsConj (diagonal C x) (diagonal C y)) (hx : ∃ g, ConjugatesOutside S K x g) :
    ∃ g, ConjugatesOutside S K y g := by
  obtain ⟨g, hg⟩ := hx
  obtain ⟨a, ha⟩ := isConj_iff.mp h
  refine ⟨g * a⁻¹, fun v hv => ?_⟩
  let l := AdelicGroupPoints.atPlace F C.G v
  change l (g * a⁻¹) * l (diagonal C y) * (l (g * a⁻¹))⁻¹ ∈ K v
  rw [← ha, map_mul, map_inv, map_mul, map_mul, map_inv]
  have he : l g * (l a)⁻¹ * (l a * l (diagonal C x) * (l a)⁻¹) * (l g * (l a)⁻¹)⁻¹ =
      l g * l (diagonal C x) * (l g)⁻¹ := by group
  rw [he]
  exact hg v hv

/-- The indicator is constant under adelic conjugacy for semisimple sections
in a component with simply connected derived group. -/
theorem weight_of_diagonal (hQ : Q.toMultipleGroup.SimplyConnectedDerived) (i : Q.Index)
    (K : Levels (Q.component i).G) {s t : (Q.component i).points}
    (hs : (Q.component i).Semisimple s) (ht : (Q.component i).Semisimple t)
    (h : IsConj (diagonal (Q.component i) s) (diagonal (Q.component i) t)) :
    invariantWeight (Q.component i).reductive S K s =
      invariantWeight (Q.component i).reductive S K t := by
  have hc (a : (Q.component i).points) (ha : (Q.component i).Semisimple a) :=
    (semisimpleCentralizer F _ (Q.component i).reductive a
      ((Component.semisimple_iff _ _).mp ha)).2 (hQ i)
  have he : IsElliptic (Q.component i).reductive s ↔ IsElliptic (Q.component i).reductive t := by
    apply GeometricEllipticity.elliptic_iff _ (hc s hs) (hc t ht)
    obtain ⟨g, hg⟩ := geometric_conj_iff.mp (geometric_of_diagonal (Q := Q) (i := i) h)
    exact isConj_iff.mpr ⟨g⁻¹, by rwa [inv_inv, eq_comm]⟩
  unfold invariantWeight
  exact if_congr (and_congr he ⟨outside_of_diagonal h, outside_of_diagonal h.symm⟩) rfl rfl

end RationalSS

namespace RationalFibre

variable (hQ : Q.toMultipleGroup.SimplyConnectedDerived) {d e : RationalFibre q c}

include hQ

theorem fibreWeight_eq_of_adelicClass (L : ∀ j, Levels (Q.component j).G)
    (rep : ∀ a : RationalFibre q c, (Q.component a.val.1).points)
    (hrep : ∀ a, ConjClasses.mk (rep a) = a.val.2.val) (h : d.adelicClass = e.adelicClass) :
    fibreWeight q c L rep d = fibreWeight q c L rep e := by
  rw [fibreWeight_eq rep hrep, fibreWeight_eq rep hrep]
  obtain ⟨⟨j, a⟩, ha⟩ := e
  have hi : j = d.val.1 := congrArg Sigma.fst h.symm
  subst j
  exact RationalSS.weight_of_diagonal hQ d.val.1 _ d.val.2.semisimple a.semisimple
    (ConjClasses.mk_eq_mk_iff_isConj.mp (eq_of_heq (Sigma.mk.inj h).2))

/-- Factor out the indicator at a single anchor, retaining all rational classes
in the unweighted inner sum. -/
theorem adelicRow_weight (L : ∀ j, Levels (Q.component j).G)
    (rep : ∀ a : RationalFibre q c, (Q.component a.val.1).points)
    (hrep : ∀ a, ConjClasses.mk (rep a) = a.val.2.val) (f : RationalFibre q c → ℂ)
    {a : AdelicImage q c} (hd : d.adelicClass = a.val) :
    adelicRow (fun e => fibreWeight q c L rep e * f e) a =
      fibreWeight q c L rep d * ∑ᶠ z, f (d.adelicBlockEquiv z).val := by
  rw [adelicRow_eq _ d hd, ← smul_eq_mul, smul_finsum]
  apply finsum_congr
  intro z
  rw [fibreWeight_eq_of_adelicClass hQ L rep hrep (d.adelicBlockEquiv z).property, smul_eq_mul]

variable {K : ∀ i, Levels (G.component i).G}

/-- When all nonzero weights have bounded lifts, any such lift makes every
rational class in the same adelic block eligible for a bounded lift. -/
theorem BoundedRep.of_adelicClass (p : BoundedRep K d)
    (hr : ∀ a : RationalFibre q c,
      fibreWeight q c (q.imageLevels K) (fun u => u.val.2.rep) a ≠ 0 → Nonempty (BoundedRep K a))
    (h : e.adelicClass = d.adelicClass) : Nonempty (BoundedRep K e) := by
  apply hr
  rw [fibreWeight_eq_of_adelicClass hQ _ _ (fun a => a.val.2.mk_rep) h]
  exact p.weight_ne_zero rationalComponentRatio

end RationalFibre
end Langlands.Stabilization.Geometric.Descent
