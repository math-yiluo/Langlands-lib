import Langlands.Endoscopy.Tempered.CliffordRestrictionStatement
import Langlands.Representation.Character.TransportProof
import Langlands.Representation.Clifford.Twist
import Langlands.Representation.Smooth.Schur.Proof

/-! # Character and operator traces for an index-two restriction -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange

universe g v w i

namespace Restriction

variable {G : Type g} [Group G] {H : Subgroup G} {ε : G}
  {W : Type w} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ H W}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

private theorem square (ρ : Representation ℂ G V) (hε : ε * ε = 1) (v : V) :
    ρ ε (ρ ε v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, hε, map_one, Module.End.one_apply]

private abbrev column (ε : G) (ρ : Representation ℂ G V)
    (j : σ.IntertwiningMap (ρ.comp H.subtype)) : W × W →ₗ[ℂ] V :=
  j.toLinearMap.coprod (ρ ε ∘ₗ j.toLinearMap)

private theorem column_swap (hε : ε * ε = 1)
    (j : σ.IntertwiningMap (ρ.comp H.subtype)) (x y : W) :
    ρ ε (column ε ρ j (x, y)) = column ε ρ j (y, x) := by
  change ρ ε (j x + ρ ε (j y)) = j y + ρ ε (j x)
  rw [map_add, square ρ hε, add_comm]

private theorem column_act {c : H → H} (hc : ∀ h : H, (h : G) * ε = ε * (c h : G))
    (j : σ.IntertwiningMap (ρ.comp H.subtype)) (h : H) (x y : W) :
    ρ h (column ε ρ j (x, y)) = column ε ρ j (σ h x, σ (c h) y) := by
  change ρ h (j x + ρ ε (j y)) = j (σ h x) + ρ ε (j (σ (c h) y))
  rw [map_add, j.isIntertwining, j.isIntertwining]
  change ρ h (j x) + ρ h (ρ ε (j y)) = ρ h (j x) + ρ ε (ρ (c h) (j y))
  rw [← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply]

section Trace

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (ν : Measure H) [ν.IsHaarMeasure] {c : H ≃ₜ* H}

omit [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H] in
private theorem twice_average (D : Distribution H) (f : SchwartzBruhat H) :
    2 * D (outerAverage c f) = D f + D (Hecke.TestFunction.pullback c.symm.toHomeomorph f) := by
  rw [outerAverage, map_smul, map_add, smul_eq_mul, mul_inv_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]

private theorem transport (hp : MeasurePreserving c ν ν) (hσ : IsAdmissible σ)
    (hcσ : IsAdmissible (σ.comp c.toMonoidHom)) (S : Module.End ℂ W) (f : SchwartzBruhat H) :
    twistedDistribution ν (σ.comp c.toMonoidHom) hcσ S f =
      twistedDistribution ν σ hσ S (Hecke.TestFunction.pullback c.symm.toHomeomorph f) := by
  rw [twistedDistribution_apply, twistedDistribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  ext x
  exact Character.integratedAction_comp_automorphism ν σ hσ.1 c hp hcσ.1 f (S x)

theorem pieces_trace (hc : ∀ h : H, (h : G) * ε = ε * (c h : G)) (hp : MeasurePreserving c ν ν)
    (hσ : IsAdmissible σ) (hρ : IsAdmissible (ρ.comp H.subtype))
    (j : σ.IntertwiningMap (ρ.comp H.subtype)) (hj : ConjugatePieces H ε ρ σ j)
    (T : Module.End ℂ V) (S : Module.End ℂ W) (hT : ∀ v, T (ρ ε v) = ρ ε (T v))
    (hS : T ∘ₗ j.toLinearMap = j.toLinearMap ∘ₗ S) (f : SchwartzBruhat H) :
    twistedDistribution ν (ρ.comp H.subtype) hρ T f =
      2 * twistedDistribution ν σ hσ S (outerAverage c f) := by
  let e := LinearEquiv.ofBijective (column ε ρ j) hj
  let p := LinearMap.snd ℂ W W ∘ₗ e.symm.toLinearMap
  have proj (x y : W) : p (column ε ρ j (x, y)) = y := by
    change (e.symm (e (x,y))).2 = y
    rw [e.symm_apply_apply]
  have col (x : W) : column ε ρ j (x, 0) = j x := by
    change j x + ρ ε (j 0) = j x
    rw [map_zero, map_zero, add_zero]
  let q : Representation.IntertwiningMap (ρ.comp H.subtype) (σ.comp c.toMonoidHom) :=
    { toLinearMap := p
      isIntertwining' := by
        intro h
        ext v
        obtain ⟨⟨x,y⟩, rfl⟩ := hj.surjective v
        change p (ρ h (column ε ρ j (x, y))) = σ (c h) (p (column ε ρ j (x, y)))
        rw [column_act hc, proj, proj] }
  have inj : Function.Injective j := by
    intro x y h
    have hxy : column ε ρ j (x, 0) = column ε ρ j (y, 0) := by rw [col, col, h]
    exact congrArg Prod.fst (hj.injective hxy)
  have sur : Function.Surjective q := fun y => ⟨column ε ρ j (0, y), proj 0 y⟩
  have exactness : LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      change p (j x) = 0
      rw [← col, proj]
    · obtain ⟨⟨x,y⟩, rfl⟩ := hj.surjective v
      change p (column ε ρ j (x, y)) = 0 → ∃ z, j z = column ε ρ j (x, y)
      rw [proj]
      rintro rfl
      exact ⟨x, (col x).symm⟩
  have hq : q.toLinearMap ∘ₗ T = S ∘ₗ q.toLinearMap := by
    ext v
    obtain ⟨⟨x,y⟩, rfl⟩ := hj.surjective v
    have comm (z : W) : T (j z) = j (S z) := LinearMap.congr_fun hS z
    have eq : T (column ε ρ j (x, y)) = column ε ρ j (S x, S y) := by
      change T (j x + ρ ε (j y)) = j (S x) + ρ ε (j (S y))
      rw [map_add, hT, comm, comm]
    change p (T (column ε ρ j (x, y))) = S (p (column ε ρ j (x, y)))
    rw [eq, proj, proj]
  have hcσ := isAdmissible_comp_continuousMulEquiv σ c hσ
  rw [twistedDistribution_shortExact ν hσ hρ hcσ j q inj sur exactness S T S hS hq,
    LinearMap.add_apply, twice_average, transport ν hp hσ hcσ]

end Trace

section Algebra

variable {c : H → H}

private theorem column_surjective (hε : ε * ε = 1)
    (cover : ∀ x : G, x ∈ H ∨ ∃ h : H, x = ε * h)
    (hc : ∀ h : H, (h : G) * ε = ε * (c h : G))
    (hir : ρ.IsIrreducible) (j : σ.IntertwiningMap (ρ.comp H.subtype)) (hne : j ≠ 0) :
    Function.Surjective (column ε ρ j) := by
  let X : Subrepresentation ρ :=
    { toSubmodule := LinearMap.range (column ε ρ j)
      apply_mem_toSubmodule := by
        rintro g _ ⟨⟨x,y⟩, rfl⟩
        rcases cover g with hg | ⟨h, rfl⟩
        · exact ⟨_, (column_act hc j ⟨g,hg⟩ x y).symm⟩
        · rw [map_mul, Module.End.mul_apply, column_act hc, column_swap hε]
          exact ⟨_, rfl⟩ }
  rcases hir.eq_bot_or_eq_top X with h | h
  · exfalso
    apply hne
    ext x
    have hx : j x ∈ X.toSubmodule := by
      refine ⟨(x,0), ?_⟩
      change j x + ρ ε (j 0) = j x
      rw [map_zero, map_zero, add_zero]
    rw [h] at hx
    exact (Submodule.mem_bot ℂ).mp hx
  · apply LinearMap.range_eq_top.mp
    change X.toSubmodule = ⊤
    rw [h]
    rfl

private theorem pieces_of_not_surjective (hε : ε * ε = 1)
    (cover : ∀ x : G, x ∈ H ∨ ∃ h : H, x = ε * h)
    (hc : ∀ h : H, (h : G) * ε = ε * (c h : G))
    (hi : σ.IsIrreducible) (hir : ρ.IsIrreducible)
    (j : σ.IntertwiningMap (ρ.comp H.subtype)) (hne : j ≠ 0) (hn : ¬Function.Surjective j) :
    ConjugatePieces H ε ρ σ j := by
  have sur := column_surjective hε cover hc hir j hne
  let X : Subrepresentation σ :=
    { toSubmodule := (LinearMap.range (ρ ε ∘ₗ j.toLinearMap)).comap j.toLinearMap
      apply_mem_toSubmodule := by
        rintro h x ⟨y, hy⟩
        refine ⟨σ (c h) y, ?_⟩
        change ρ ε (j y) = j x at hy
        change ρ ε (j (σ (c h) y)) = j (σ h x)
        rw [j.isIntertwining, j.isIntertwining]
        change ρ ε (ρ (c h) (j y)) = ρ h (j x)
        rw [← Module.End.mul_apply, ← map_mul, ← hc, map_mul, Module.End.mul_apply, hy] }
  have hbot : X = ⊥ := by
    refine (hi.eq_bot_or_eq_top X).resolve_right fun h => hn ?_
    intro v
    obtain ⟨⟨x,y⟩,rfl⟩ := sur v
    have hy : y ∈ X.toSubmodule := by rw [h]; exact Submodule.mem_top
    obtain ⟨z,hz⟩ := hy
    change ρ ε (j z) = j y at hz
    refine ⟨x + z, ?_⟩
    change j (x + z) = j x + ρ ε (j y)
    rw [map_add, ← hz, square ρ hε]
  have inj := (Representation.IsIrreducible.injective_or_eq_zero j).resolve_right hne
  refine ⟨?_, sur⟩
  change Function.Injective (column ε ρ j)
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ h
  change j x + ρ ε (j y) = 0 at h
  have hx : x ∈ X.toSubmodule := by
    refine ⟨-y, ?_⟩
    change ρ ε (j (-y)) = j x
    rw [map_neg, map_neg, ← eq_neg_of_add_eq_zero_left h]
  rw [hbot] at hx
  have hx0 := (Submodule.mem_bot ℂ).mp hx
  rw [hx0, map_zero, zero_add] at h
  have hy0 : y = 0 := inj (by rw [← square ρ hε (j y), h, map_zero, map_zero])
  rw [hx0, hy0]
  rfl

variable {U : Type v} [AddCommGroup U] [Module ℂ U] {τ : Representation ℂ G U}

private theorem vanishes (cover : ∀ x : G, x ∈ H ∨ ∃ h : H, x = ε * h)
    (hir : ρ.IsIrreducible) (hit : τ.IsIrreducible) (hne : ¬Nonempty (ρ.Equiv τ))
    (A : V →ₗ[ℂ] U) (hA : ∀ h : H, ∀ x, A (ρ h x) = τ h (A x))
    (hε : ∀ x, A (ρ ε x) = τ ε (A x)) (x : V) : A x = 0 := by
  let F : ρ.IntertwiningMap τ :=
    { toLinearMap := A
      isIntertwining' := by
        intro g
        ext v
        change A (ρ g v) = τ g (A v)
        rcases cover g with h | ⟨h, rfl⟩
        · exact hA ⟨g,h⟩ v
        · rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hε, hA] }
  have hz : F = 0 :=
    (Representation.IsIrreducible.bijective_or_eq_zero F).resolve_left fun hb =>
      hne ⟨F.ofBijective hb⟩
  change F x = 0
  rw [hz]
  rfl

private theorem unique_of_pieces (hε : ε * ε = 1)
    (cover : ∀ x : G, x ∈ H ∨ ∃ h : H, x = ε * h)
    (hc : ∀ h : H, (h : G) * ε = ε * (c h : G))
    (hir : ρ.IsIrreducible) (hit : τ.IsIrreducible)
    (j : σ.IntertwiningMap (ρ.comp H.subtype)) (hj : ConjugatePieces H ε ρ σ j)
    (k : σ.IntertwiningMap (τ.comp H.subtype)) (hk : k ≠ 0) : Nonempty (ρ.Equiv τ) := by
  by_contra hn
  let e := LinearEquiv.ofBijective (column ε ρ j) hj
  let A := column ε τ k ∘ₗ e.symm.toLinearMap
  have ha (x y : W) : A (column ε ρ j (x,y)) = column ε τ k (x,y) := by
    change column ε τ k (e.symm (e (x,y))) = _
    rw [e.symm_apply_apply]
  have act (h : H) (v : V) : A (ρ h v) = τ h (A v) := by
    obtain ⟨⟨x,y⟩, rfl⟩ := hj.surjective v
    rw [column_act hc, ha, ha, column_act hc]
  have swap (v : V) : A (ρ ε v) = τ ε (A v) := by
    obtain ⟨⟨x,y⟩, rfl⟩ := hj.surjective v
    rw [column_swap hε, ha, ha, column_swap hε]
  apply hk
  ext x
  have eq := vanishes cover hir hit hn A act swap (column ε ρ j (x,0))
  rw [ha] at eq
  change k x + τ ε (k 0) = 0 at eq
  rw [map_zero, map_zero, add_zero] at eq
  exact eq

private theorem anti_of_distinct (hε : ε * ε = 1)
    (cover : ∀ x : G, x ∈ H ∨ ∃ h : H, x = ε * h)
    (hc : ∀ h : H, (h : G) * ε = ε * (c h : G))
    (hir : ρ.IsIrreducible) (hit : τ.IsIrreducible) (hne : ¬Nonempty (ρ.Equiv τ))
    (A : V →ₗ[ℂ] U) (hA : ∀ h : H, ∀ x, A (ρ h x) = τ h (A x)) (v : V) :
    A (ρ ε v) = -τ ε (A v) := by
  let B := A + τ ε ∘ₗ A ∘ₗ ρ ε
  have act (h : H) (x : V) : B (ρ h x) = τ h (B x) := by
    have hc' : ε * (h : G) = (c h : G) * ε := by
      calc
        ε * (h : G) = ε * ((h : G) * ε) * ε := by simp only [mul_assoc, hε, mul_one]
        _ = (c h : G) * ε := by rw [hc, ← mul_assoc, hε, one_mul]
    have eq : ρ ε (ρ h x) = ρ (c h) (ρ ε x) := by
      rw [← Module.End.mul_apply, ← map_mul, hc', map_mul, Module.End.mul_apply]
    change A (ρ h x) + τ ε (A (ρ ε (ρ h x))) = τ h (A x + τ ε (A (ρ ε x)))
    rw [eq, hA, hA, map_add]
    congr 1
    rw [← Module.End.mul_apply, ← map_mul, ← hc, map_mul, Module.End.mul_apply]
  have swap (x : V) : B (ρ ε x) = τ ε (B x) := by
    change A (ρ ε x) + τ ε (A (ρ ε (ρ ε x))) = τ ε (A x + τ ε (A (ρ ε x)))
    rw [map_add, square ρ hε, square τ hε, add_comm]
  have hz := vanishes cover hir hit hne B act swap (ρ ε v)
  change A (ρ ε v) + τ ε (A (ρ ε (ρ ε v))) = 0 at hz
  rw [square ρ hε] at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem no_self_twist [TopologicalSpace G] (hε : ε * ε = 1)
    (hir : Representation.IsIrreducible (ρ.comp H.subtype))
    (ha : IsAdmissible (ρ.comp H.subtype))
    (e : Representation.Equiv (ρ.comp H.subtype) (ρ.comp H.subtype))
    (he : ∀ v, e (ρ ε v) = -ρ ε (e v)) : False := by
  obtain ⟨z,hz,_⟩ := admissibleSchur_scalarEndomorphism _ ha hir e.toIntertwiningMap
  have hs (v : V) : e v = z • v := by
    change e.toIntertwiningMap v = z • v
    rw [hz]
    rfl
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H)
    (Representation.asModule (ρ.comp H.subtype))
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hp : e (ρ ε v) = ρ ε (e v) := by rw [hs, hs, map_smul]
  have hzv : ρ ε (e v) = 0 := by
    have h := hp.symm.trans (he v)
    have hz' : (2 : ℂ) • ρ ε (e v) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
    exact (smul_eq_zero.mp hz').resolve_left (by norm_num)
  apply hv
  apply e.injective
  change e v = e 0
  rw [map_zero, ← square ρ hε (e v), hzv, map_zero]

private theorem only_twist {Z : Type v} [AddCommGroup Z] [Module ℂ Z]
    {π : Representation ℂ G Z} (hε : ε * ε = 1)
    (cover : ∀ x : G, x ∈ H ∨ ∃ h : H, x = ε * h)
    (hc : ∀ h : H, (h : G) * ε = ε * (c h : G))
    (hir : ρ.IsIrreducible) (hit : τ.IsIrreducible) (hip : π.IsIrreducible)
    (j : Representation.Equiv σ (ρ.comp H.subtype))
    (e : Representation.Equiv (ρ.comp H.subtype) (π.comp H.subtype))
    (he : ∀ v, e (ρ ε v) = -π ε (e v))
    (k : σ.IntertwiningMap (τ.comp H.subtype)) (hk : k ≠ 0)
    (hne : ¬Nonempty (ρ.Equiv τ)) : Nonempty (π.Equiv τ) := by
  by_contra hd
  let A := k.toLinearMap ∘ₗ j.toLinearEquiv.symm.toLinearMap
  have hA (h : H) (x : V) : A (ρ h x) = τ h (A x) := by
    change k (j.symm.toIntertwiningMap ((ρ.comp H.subtype) h x)) =
      (τ.comp H.subtype) h (k (j.symm.toIntertwiningMap x))
    rw [j.symm.toIntertwiningMap.isIntertwining, k.isIntertwining]
  have hanti := anti_of_distinct hε cover hc hir hit hne A hA
  let B := A ∘ₗ e.toLinearEquiv.symm.toLinearMap
  have hB (h : H) (x : Z) : B (π h x) = τ h (B x) := by
    change A (e.symm.toIntertwiningMap ((π.comp H.subtype) h x)) =
      τ h (A (e.symm.toIntertwiningMap x))
    rw [e.symm.toIntertwiningMap.isIntertwining]
    exact hA h _
  have be (v : V) : B (e v) = A v := by
    change A (e.toLinearEquiv.symm (e.toLinearEquiv v)) = A v
    rw [LinearEquiv.symm_apply_apply]
  have commute (z : Z) : B (π ε z) = τ ε (B z) := by
    obtain ⟨v,rfl⟩ := e.surjective z
    change B (π ε (e v)) = τ ε (B (e v))
    rw [be, ← neg_eq_iff_eq_neg.mpr (he v), map_neg, be, hanti, neg_neg]
  apply hk
  ext x
  have h := vanishes cover hip hit hd B hB commute (e (j x))
  rw [be] at h
  change k (j.toLinearEquiv.symm (j.toLinearEquiv x)) = 0 at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

end Algebra

section Packet

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  (ν : Measure H) [ν.IsHaarMeasure] {c : H ≃ₜ* H}

private theorem average_of_equiv (hε : ε * ε = 1)
    (hc : ∀ h : H, (h : G) * ε = ε * (c h : G)) (hp : MeasurePreserving c ν ν)
    (hσ : IsAdmissible σ) (hρ : IsAdmissible (ρ.comp H.subtype))
    (e : Representation.Equiv σ (ρ.comp H.subtype)) (f : SchwartzBruhat H) :
    2 * Character.distribution ν σ hσ (outerAverage c f) =
      2 * Character.distribution ν (ρ.comp H.subtype) hρ f := by
  have h₁ := Character.distribution_eq_of_equivariant ν σ hσ (ρ.comp H.subtype) hρ
    e.toLinearEquiv e.toIntertwiningMap.isIntertwining
  let r := LinearEquiv.ofBijective (ρ ε) (Function.Involutive.bijective (square ρ hε))
  have hcσ := isAdmissible_comp_continuousMulEquiv σ c hσ
  have h₂ : Character.distribution ν (σ.comp c.toMonoidHom) hcσ =
      Character.distribution ν (ρ.comp H.subtype) hρ := by
    apply Character.distribution_eq_of_equivariant _ _ _ _ _ (e.toLinearEquiv.trans r)
    intro h x
    change ρ ε (e.toIntertwiningMap (σ (c h) x)) = ρ h (ρ ε (e.toIntertwiningMap x))
    rw [e.toIntertwiningMap.isIntertwining]
    change ρ ε (ρ (c h) (e x)) = ρ h (ρ ε (e x))
    rw [← Module.End.mul_apply, ← map_mul, ← hc, map_mul, Module.End.mul_apply]
  have he := transport ν hp hσ hcσ 1 f
  rw [twistedDistribution_one, twistedDistribution_one] at he
  rw [twice_average, ← he, h₁, h₂, two_mul]

theorem fibre (hε : ε * ε = 1) (cover : ∀ x : G, x ∈ H ∨ ∃ h : H, x = ε * h)
    (hc : ∀ h : H, (h : G) * ε = ε * (c h : G)) (hp : MeasurePreserving c ν ν)
    (hσ : IsAdmissible σ) (hi : σ.IsIrreducible)
    {I : Type i} [Fintype I] [Nonempty I] {X : I → Type v}
    [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    (π : ∀ a, Representation ℂ G (X a)) (hπ : ∀ a, IsAdmissible ((π a).comp H.subtype))
    (hir : ∀ a, (π a).IsIrreducible) (sep : ∀ a b, Nonempty ((π a).Equiv (π b)) → a = b)
    (occurs : ∀ a, ∃ j : σ.IntertwiningMap ((π a).comp H.subtype), j ≠ 0)
    (sign : ∀ a, ∃ b, ∃ e : Representation.Equiv ((π a).comp H.subtype) ((π b).comp H.subtype),
      ∀ v, e (π a ε v) = -π b ε (e v)) (f : SchwartzBruhat H) :
    ∑ a, Character.distribution ν ((π a).comp H.subtype) (hπ a) f =
      2 * Character.distribution ν σ hσ (outerAverage c f) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty I›
  obtain ⟨j, hj⟩ := occurs a
  by_cases sur : Function.Surjective j
  · let E := j.ofBijective
      ⟨(Representation.IsIrreducible.injective_or_eq_zero j).resolve_right hj, sur⟩
    obtain ⟨b, e, he⟩ := sign a
    have hab : a ≠ b := by
      rintro rfl
      exact no_self_twist hε (Clifford.isIrreducible_of_equiv E hi) (hπ a) e he
    have hall : (Finset.univ : Finset I) = {a, b} := by
      ext d
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h : d = a
      · exact Or.inl h
      obtain ⟨k,hk⟩ := occurs d
      exact Or.inr (sep b d (only_twist hε cover hc (hir a) (hir d) (hir b) E e he k hk
        fun h' => h (sep a d h').symm)).symm
    have hdist := Character.distribution_eq_of_equivariant ν _ (hπ a) _ (hπ b)
      e.toLinearEquiv e.toIntertwiningMap.isIntertwining
    rw [hall, Finset.sum_pair hab, average_of_equiv ν hε hc hp hσ (hπ a) E, hdist, two_mul]
  · have pieces := pieces_of_not_surjective hε cover hc hi (hir a) j hj sur
    have hall : (Finset.univ : Finset I) = {a} := by
      ext d
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      obtain ⟨k,hk⟩ := occurs d
      exact (sep a d (unique_of_pieces hε cover hc (hir a) (hir d) j pieces k hk)).symm
    rw [hall, Finset.sum_singleton]
    have h := pieces_trace ν hc hp hσ (hπ a) j pieces 1 1 (fun _ => rfl) rfl f
    rw [twistedDistribution_one, twistedDistribution_one] at h
    exact h

end Packet
end Restriction

/-- The index-two comparison of the two traces with the connected average. -/
theorem cliffordRestriction : CliffordRestrictionStatement.{g,v,w,i} := by
  intro G _ _ _ _ _ H _ _ _ ν _ ε c _ hε cover hc hp W _ _ σ hσ
  constructor
  · intro V _ _ ρ hρ j
    exact Restriction.pieces_trace ν hc hp hσ hρ j
  · intro hi I _ _ X _ _ π hπ
    exact Restriction.fibre ν hε cover hc hp hσ hi π hπ

end Langlands.Endoscopy.Tempered
