import Langlands.Endoscopy.Weighted.AdjacentPinningShift

/-! # Exceptional reflection tests on a signed complex -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.Adjacent
open Principal TorusLogarithm

variable {G I U V P K M : Type*} [Group G] [Fintype I] [CommGroup U] [CommGroup V]
  [CommGroup P] [CommGroup K] [CommGroup M] [MulDistribMulAction G M]
  {C : TorusComplex G U V} {a : G →* MulAut K} {s : RootSigns G I}
  {h : G} {i : I} {R : Adjacent U P} {S : Adjacent V P} {r : s.Coordinates a C}

/-- Reflection and centralizer actions needed on the original tori. -/
structure SliceAction (R : Adjacent U P) (S : Adjacent V P) (r : s.Coordinates a C)
    (h : G) (i : I) : Prop where
  single : ∀ j, s.neg h j = true ↔ j = i
  back : s.back h i = i
  scalar : ∀ t, a h t = t
  fixed₀ : ∀ u ∈ R.kernel, C.act₀ h u = u
  fixed₁ : ∀ v ∈ S.kernel, C.act₁ h v = v
  kills : ∀ v ∈ S.kernel, r.root i v = 1
  stable : ∀ g, g * h = h * g → ∀ v ∈ S.kernel, C.act₁ g v ∈ S.kernel
  diff : ∀ u ∈ R.kernel, C.d u ∈ S.kernel

namespace SliceAction
variable (D : SliceAction R S r h i)

def cochain : R.Permutes (MulEquiv.refl _) i (r.common.full.act₀ h) where
  back := s.back h
  base u hu := by
    change C.act₀ h u.1 * (r.inversion h (s.act a h u.2))⁻¹ = u.1
    have hi : u.2 i = 1 := hu.2
    rw [D.fixed₀ _ hu.1,r.inversion_at h i D.single,RootSigns.act_apply,D.back,hi,
      map_one,map_one,inv_one,mul_one]
  aux u _ j := D.scalar _

def point : S.Permutes (MulEquiv.refl _) i (r.common.full.act₁ h) where
  back := s.back h
  base u hu := D.fixed₁ _ hu.1
  aux u hu j := by
    change a h (u.2 (s.back h j)) * (if s.neg h j then (r.root j (C.act₁ h u.1))⁻¹ else 1) =
      u.2 (s.back h j)
    rw [D.scalar,D.fixed₁ _ hu.1]
    split
    · rename_i hj
      rw [(D.single _).mp hj,D.kills _ hu.1,inv_one,mul_one]
    · rw [mul_one]

include D in
theorem stable_point (g : G) (hg : g * h = h * g) (v : V × (I → K))
    (hv : v ∈ S.slice (MulEquiv.refl _) i) :
    r.common.full.act₁ g v ∈ S.slice (MulEquiv.refl _) i := by
  have he := D.stable g hg _ hv.1
  refine ⟨he,?_⟩
  have hi : v.2 i = 1 := hv.2
  change a g (v.2 (s.back g i)) * (if s.neg g i then (r.root i (C.act₁ g v.1))⁻¹ else 1) = 1
  rw [s.back_central h i D.single D.back hg,hi,map_one,D.kills _ he,inv_one,ite_self,one_mul]

include D in
theorem differential (u : U × (I → K)) (hu : u ∈ R.slice (MulEquiv.refl _) i) :
    r.common.full.d u ∈ S.slice (MulEquiv.refl _) i := ⟨D.diff _ hu.1,hu.2⟩

/-- Take the entire preimage of the point slice to get stability of the
cochain subgroup under the centralizer by equivariance. -/
def logs : LogSupport r.common.full h where
  cochain := (S.slice (MulEquiv.refl (I → K)) i).comap r.common.full.d
  point := S.slice (MulEquiv.refl _) i
  stable₀ g hg u hu := by
    rw [Subgroup.mem_comap,r.common.full.equivariant]
    exact D.stable_point g hg _ hu
  stable₁ := D.stable_point
  differential _ hu := (Subgroup.mem_comap.mp hu)

end SliceAction

section Period
variable {A B T W : Type*} [CommGroup A] [CommGroup B] [CommGroup T] [CommGroup W]
  {L : TorusComplex G A B} {Y : TorusComplex G T W} {p : L.Map Y}
  {x : (G → U × (I → K)) × (V × (I → K))} {z : (G → T) × W}

/-- Geometric positive side. It suffices to test the one period on
points in the two-root kernel with trivial distinguished coordinate. -/
theorem Supported.period (H : Supported R S i r.common.full h x)
    (D : SliceAction R S r h i) (E : TorusLogCup r.common.full p M)
    (hU : ∀ u : U, ∃ t, t ^ 2 = u) (hV : ∀ v : V, ∃ t, t ^ 2 = v)
    (hK : ∀ v : K, ∃ t, t ^ 2 = v)
    (l : A) (hl : p.f₀ l = z.1 h) (k : p.f₀.ker) (hk : k.val = l * L.act₀ h l)
    (he : ∀ v ∈ S.slice (MulEquiv.refl (I → K)) i, E.right k v = 1) :
    DescentTest E h x z :=
  DescentTest.of_kernel H.cycle
    (R.normKernel S _ i D.cochain D.point hU hV hK D.stable_point D.differential)
    l hl k hk he H.one H.point H.central

end Period

section Cube
variable {A B Q F T W : Type*} [CommGroup A] [CommGroup B] [CommGroup Q] [CommGroup F]
  [CommGroup T] [CommGroup W] {X : TorusComplex G T W} {L : TorusComplex G A B}
  {b : G →* MulAut F} {t : s.Coordinates b L} {J : Adjacent A Q} {N : Adjacent B Q}
  {p : t.common.full.Map r.common.full} {x : (G → T) × W}
  {z : (G → U × (I → K)) × (V × (I → K))}

/-- Dual positive side. A coordinatewise exponential compatible with the
adjacent pairs lifts the cubed centralizer data to fixed logarithms. -/
theorem Supported.cube (H : Supported R S i r.common.full h z)
    (D : SliceAction R S r h i) (D' : SliceAction J N t h i)
    (E : TorusLogCup X p M) (hr : r.common.full.regular (z ^ 3).1)
    (e₀ : A →* U) (e₁ : B →* V) (q : (I → F) →* (I → K)) (w : F →* K) (f : Q →* P)
    (h₀ : J.Map R e₀ f) (h₁ : N.Map S e₁ f)
    (he₀ : Function.Surjective e₀) (he₁ : Function.Surjective e₁)
    (hw : Function.Surjective w) (hq : ∀ u j, q u j = w (u j))
    (hp₀ : p.f₀ = e₀.prodMap q) (hp₁ : p.f₁ = e₁.prodMap q)
    (he : ∀ v : p.f₁.ker, v.val ∈ N.slice (MulEquiv.refl (I → F)) i → E.left v (x.1 h) = 1) :
    DescentTest E h x z := by
  refine DescentTest.of_fixed H.cycle hr D'.logs H.one he ?_ ?_
  · intro g hg hfix
    obtain ⟨u,hu,hfu,heu⟩ := h₀.fixed_cube he₀ D'.cochain D.cochain rfl q w hw hq _
      (H.central g hg) hfix
    exact ⟨u,D'.differential u hu,hfu,by rw [hp₀,heu]⟩
  · intro hfix
    rw [hp₁]
    exact h₁.fixed_cube he₁ D'.point D.point rfl q w hw hq _ H.point hfix

end Cube
end Langlands.Endoscopy.Weighted.WeylCup.Adjacent
