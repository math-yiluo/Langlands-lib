import Langlands.Endoscopy.Tempered.CriticalGlobalStatement

/-! # The simultaneous products on the designated global forms -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Simultaneous MokComponents

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n M J Z T Q U₁ V₁

private theorem labelledProducts {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    {κ : Type} {odd : κ → Bool} {A B : LabelledTerms odd} {tag : κ → E.index}
    (eq : A = B)
    (h : Signs.MokProducts.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,U₁,V₁}
      E.A E.regime E.D odd B.1 B.2 tag) :
    Signs.MokProducts.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,U₁,V₁}
      E.A E.regime E.D odd A.1 A.2 tag := by
  subst A
  exact h

set_option maxHeartbeats 1200000 in
theorem criticalGlobal : CriticalGlobalStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,
    W,Y,k,R,d,m,n,M,J,Z,T,Q,U₁,V₁} := by
  intro forms components signs torus mok two pure prod component image signs₀ hs ha
    F grp top L 𝒜 spectral N build H degree P E matchE assembled finite tests deg lower
  obtain ⟨D, pairs⟩ := build H degree P E matchE assembled finite tests deg lower
  obtain ⟨ρ, α, hρ, hα, labels, applyForms⟩ :=
    forms components signs torus mok E.A E.regime E.D E.inputs D.ψ D.det
  obtain ⟨R, construct⟩ := pairs ρ α hρ hα
  obtain ⟨_, X, C, barred, adjoint, roots, identities, sep, products, pureTerms⟩ :=
    two pure prod component image signs₀ hs ha D.ψ D.abelian D.barred D.adjoint D.roots
      D.split E.D E.inputs D.places D.admissible (fun i => α i.val) R D.j
  obtain ⟨generic, unitary, ordinary⟩ :=
    applyForms hs ha X identities (D.places.test D.admissible D.split) pureTerms
  obtain ⟨arthurAt, mokAt⟩ := construct X C barred adjoint roots identities sep products
  constructor
  · intro h
    have gen := generic (D.generic h)
    have terms := (ordinary (D.rotations h)).1
    obtain ⟨reg, single, dual, exc⟩ := arthurAt h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hreg hcard
      obtain ⟨A, eq, _⟩ := reg hreg hcard
      exact ⟨A, eq.symm ▸ terms⟩
    · intro hreg hcard
      obtain ⟨A, eq⟩ := single hreg hcard
      exact ⟨A, eq.symm ▸ terms⟩
    · intro hd hcard
      obtain ⟨A, eq⟩ := dual hd hcard
      exact ⟨A, eq.symm ▸ gen, eq.symm ▸ terms⟩
    · intro he
      obtain ⟨A, eq⟩ := exc he
      exact ⟨A, eq.symm ▸ gen, eq.symm ▸ terms⟩
  · intro h
    obtain ⟨reg, single, dual, exc, triple⟩ := mokAt h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hr q r card count pos le large tag order lab
      obtain ⟨loc, read⟩ := labels (odd1 q r) tag lab
      obtain ⟨A, eq⟩ := reg hr q r card count pos le large tag order lab loc read
      exact ⟨A, labelledProducts E eq (unitary _ tag loc read)⟩
    · intro hr card count tag order lab
      obtain ⟨loc, read⟩ := labels (odd1 1 1) tag lab
      obtain ⟨A, eq⟩ := single hr card count tag order lab loc read
      exact ⟨A, labelledProducts E eq (unitary _ tag loc read)⟩
    · intro hd card tag lab
      obtain ⟨loc, read⟩ := labels (odd2 1) (fun j => tag j.val) lab
      obtain ⟨A, eq⟩ := dual hd card tag lab loc read
      exact ⟨A, labelledProducts E eq (unitary _ _ loc read)⟩
    · intro hd r card large tag lab
      obtain ⟨loc, read⟩ := labels (odd2 r) (fun j => tag j.val) lab
      obtain ⟨A, eq⟩ := exc hd r card large tag lab loc read
      exact ⟨A, labelledProducts E eq (unitary _ _ loc read)⟩
    · intro ht r card pos tag first lab
      obtain ⟨loc, read⟩ := labels (odd3 r) tag lab
      obtain ⟨A, eq⟩ := triple ht r card pos tag first lab loc read
      exact ⟨A, labelledProducts E eq (unitary _ tag loc read)⟩

end Langlands.Endoscopy.Tempered
